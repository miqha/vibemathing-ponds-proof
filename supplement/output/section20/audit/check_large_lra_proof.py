"""Independent DAG proof checker with Boolean clauses and exact rational FM.

No Z3 import. Boolean inferences are checked propositionally; only small
arithmetic theory inferences use the unchanged section18 Fraction/FM kernel.
Unsupported proof rules fail closed. Definitions are accepted only when
their expanded conclusion is a propositional tautology.
"""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import hashlib
import importlib.util
import json
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
spec = importlib.util.spec_from_file_location("old_fm", ROOT / "output/section18/loglinear/independent_proof_check.py")
fm = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fm)
RULES = fm.RULES | {"def-axiom"}


class Boolean:
    def __init__(self):
        self.keys = {("constant",): 1}
        self.nodes = {1: ("constant",)}
        self.memo = {}
        self.atom_expr = {}
        self.expression_memo = {}
        self.entail_memo = {}
        self.stats = Counter()

    def intern(self, key):
        if key not in self.keys:
            number = len(self.keys) + 1
            self.keys[key] = number
            self.nodes[number] = key
        return self.keys[key]

    def conjunction(self, values):
        stack, flat = list(values), set()
        while stack:
            value = stack.pop()
            if value == 1:
                continue
            if value == -1 or -value in flat:
                return -1
            if value > 0 and self.nodes[value][0] == "and":
                stack.extend(self.nodes[value][1])
            else:
                flat.add(value)
        if not flat:
            return 1
        if len(flat) == 1:
            return next(iter(flat))
        return self.intern(("and", tuple(sorted(flat))))

    def disjunction(self, values):
        return -self.conjunction(-x for x in values)

    def atom(self, node):
        positive = fm.dnf(node)[0][0]
        negative = fm.dnf(node, True)[0][0]
        # The smaller normalized inequality names an opaque propositional atom;
        # the complementary inequality is represented by its negative literal.
        if repr(positive) <= repr(negative):
            key, sign = positive, 1
        else:
            key, sign = negative, -1
        number = self.intern(("linear", key))
        if number not in self.atom_expr:
            self.atom_expr[number] = node if sign == 1 else ("not", node)
        return sign * number

    def literal(self, node):
        key = id(node)
        if key in self.memo:
            return self.memo[key]
        if node == "true":
            result = 1
        elif node == "false":
            result = -1
        else:
            assert isinstance(node, tuple)
            op, *args = node
            if op == "not":
                result = -self.literal(args[0])
            elif op == "and":
                result = self.conjunction(self.literal(a) for a in args)
            elif op == "or":
                result = self.disjunction(self.literal(a) for a in args)
            elif op == "=>":
                result = self.disjunction((-self.literal(args[0]), self.literal(args[1])))
            elif op == "=":
                if fm.is_boolean(args[0]):
                    a, b = map(self.literal, args)
                    result = self.conjunction((self.disjunction((-a, b)), self.disjunction((a, -b))))
                else:
                    left, right = fm.affine(args[0]), fm.affine(args[1])
                    if left == right:
                        result = 1
                    else:
                        result = self.conjunction((self.atom(("<=", *args)), self.atom((">=", *args))))
            else:
                assert op in ("<", ">", "<=", ">=")
                d, c = fm.affine(("-", *args))
                if not d:
                    truth = {"<": c < 0, ">": c > 0, "<=": c <= 0, ">=": c >= 0}[op]
                    result = 1 if truth else -1
                else:
                    result = self.atom(node)
        self.memo[key] = result
        return result

    def expression(self, value):
        if value in self.expression_memo:
            return self.expression_memo[value]
        if value == 1:
            result = "true"
        elif value == -1:
            result = "false"
        elif value < 0:
            result = ("not", self.expression(-value))
        elif self.nodes[value][0] == "and":
            result = ("and", *(self.expression(a) for a in self.nodes[value][1]))
        else:
            result = self.atom_expr[value]
        self.expression_memo[value] = result
        return result

    def propositional_unsat(self, roots):
        clauses, pending, seen = [frozenset((r,)) for r in roots], list(roots), set()
        while pending:
            value = abs(pending.pop())
            if value in seen:
                continue
            seen.add(value)
            if value == 1:
                clauses.append(frozenset((1,)))
            elif self.nodes[value][0] == "and":
                children = self.nodes[value][1]
                clauses.extend(frozenset((-value, c)) for c in children)
                clauses.append(frozenset((value, *(-c for c in children))))
                pending.extend(children)
        def satisfiable(cs):
            while True:
                if not cs:
                    return True
                if any(not c for c in cs):
                    return False
                units = {next(iter(c)) for c in cs if len(c) == 1}
                if any(-u in units for u in units):
                    return False
                if not units:
                    break
                opposite = {-u for u in units}
                cs = [c - opposite for c in cs if not c & units]
            smallest = min(cs, key=len)
            choice = next(iter(smallest))
            return satisfiable(cs + [frozenset((choice,))]) or satisfiable(cs + [frozenset((-choice,))])
        return not satisfiable(clauses)

    def entails(self, premises, conclusion, allow_fm=True):
        key = tuple(sorted(set(premises))), conclusion, allow_fm
        if key in self.entail_memo:
            return self.entail_memo[key]
        combined = self.conjunction((*premises, -conclusion))
        if combined == -1:
            result = True
            self.stats["Boolean_normalization_entailments"] += 1
        elif self.propositional_unsat((*premises, -conclusion)):
            result = True
            self.stats["Boolean_Tseitin_DPLL_entailments"] += 1
        elif allow_fm:
            result = fm.entail([self.expression(p) for p in premises], self.expression(conclusion))
            self.stats["exact_FM_entailments"] += 1
        else:
            result = False
        self.entail_memo[key] = result
        return result

    def directly_forced(self, premise, conclusion):
        # A sufficient, purely structural implication. Unknown cases are
        # retained as open hypotheses rather than discharged by assertion.
        forced, stack = {1}, [premise]
        while stack:
            item = stack.pop()
            if item in forced:
                continue
            forced.add(item)
            if item > 1 and self.nodes[item][0] == "and":
                stack.extend(self.nodes[item][1])
        memo = {}
        def known(item):
            if item in forced:
                return True
            if item in memo:
                return memo[item]
            if abs(item) <= 1 or self.nodes[abs(item)][0] != "and":
                result = False
            elif item > 0:
                result = all(known(c) for c in self.nodes[item][1])
            else:
                result = any(known(-c) for c in self.nodes[-item][1])
            memo[item] = result
            return result
        return known(conclusion)


def check():
    started = time.monotonic()
    boolean, stats = Boolean(), Counter()
    inp = HERE / "qe_forward_input.smt2"
    proof = HERE / "qe_forward_proof.sexpr"
    assertions = [fm.expand(n[1]) for n in fm.parse(inp.read_text()) if isinstance(n, tuple) and n[0] == "assert"]
    allowed = {boolean.literal(n) for n in assertions}
    print(json.dumps({"phase": "input_parsed", "assertions": len(assertions), "seconds": time.monotonic()-started}), flush=True)
    raw = fm.parse(proof.read_text())
    assert len(raw) == 1
    root = fm.expand(raw[0])
    print(json.dumps({"phase": "proof_parsed", "seconds": time.monotonic()-started}), flush=True)
    memo = {}
    def visit(node):
        key = id(node)
        if key in memo:
            return memo[key]
        assert isinstance(node, tuple) and node[0] in RULES, ("Unsupported proof rule", node[0])
        rule, *args = node
        premises, conclusion = args[:-1], args[-1]
        number = boolean.literal(conclusion)
        assert all(isinstance(p, tuple) and p[0] in RULES for p in premises)
        children = [visit(p) for p in premises]
        opened = set().union(*(support for _, support in children)) if children else set()
        if rule == "asserted":
            assert not premises and number in allowed
        elif rule == "hypothesis":
            assert not premises
            opened.add(number)
        elif rule == "lemma":
            assert len(children) == 1 and children[0][0] == -1
            discharged = {h for h in opened if boolean.directly_forced(-number, h)}
            opened -= discharged
            stats["hypotheses_discharged"] += len(discharged)
        elif rule == "def-axiom":
            assert not premises and boolean.entails((), number, allow_fm=False), ("Invalid definition axiom", conclusion)
        else:
            assert boolean.entails([p for p, _ in children], number), ("Invalid inference", rule, conclusion)
        stats["rule_" + rule] += 1
        memo[key] = number, frozenset(opened)
        if len(memo) % 10000 == 0:
            print(json.dumps({"phase": "checked_nodes", "nodes": len(memo), "seconds": time.monotonic()-started, "checks": dict(boolean.stats)}), flush=True)
        return memo[key]
    conclusion, opened = visit(root)
    assert conclusion == -1 and not opened
    rec = {"passed": True, "independent_of_z3": True, "scope": "Only Input(x,y,T) => QE(T)", "proof_rules": dict(stats), "local_checks": dict(boolean.stats), "proof_nodes": len(memo), "assertions": len(assertions), "open_hypotheses_at_false_root": len(opened), "seconds": time.monotonic()-started, "hashes": {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest() for p in (Path(__file__), inp, proof, ROOT / "output/section18/loglinear/independent_proof_check.py")}}
    (HERE / "qe_forward_audit.json").write_text(json.dumps(rec, indent=2) + "\n")
    print(json.dumps(rec), flush=True)


if __name__ == "__main__":
    check()
