"""Small independent checker for the nine rules in the saved Z3 LRA proofs.

No Z3 import. Local semantic inferences are checked by exact rational
Fourier--Motzkin elimination, with explicit open-hypothesis discharge for
lemma. Arithmetic is affine; unsupported expressions/rules fail closed.
"""
from collections import Counter
from fractions import Fraction as F
from math import gcd, lcm
import re
import sys

sys.setrecursionlimit(20000)
RULES = {"asserted", "hypothesis", "lemma", "rewrite", "monotonicity",
         "trans", "mp", "unit-resolution", "th-lemma"}


def parse(text):
    tokens = re.findall(r"\(|\)|[^\s()]+", text)
    pos = 0
    def one():
        nonlocal pos
        t = tokens[pos]
        pos += 1
        if t != "(":
            try:
                return F(t)
            except ValueError:
                return t
        out = []
        while tokens[pos] != ")":
            out.append(one())
        pos += 1
        return tuple(out)
    roots = []
    while pos < len(tokens):
        roots.append(one())
    return roots


def expand(node, env=None):
    env = {} if env is None else env
    if not isinstance(node, tuple):
        return env.get(node, node) if isinstance(node, str) else node
    if node[0] == "let":
        child = dict(env)
        child.update({name: expand(value, env) for name, value in node[1]})
        return expand(node[2], child)
    return tuple(expand(x, env) for x in node)


def affine(node):
    if isinstance(node, F):
        return {}, node
    if isinstance(node, str):
        assert node not in ("true", "false")
        return {node: F(1)}, F(0)
    op, *args = node
    if op == "+":
        result, c = {}, F(0)
        for arg in args:
            d, k = affine(arg)
            c += k
            for name, value in d.items():
                result[name] = result.get(name, F(0)) + value
        return {name: value for name, value in result.items() if value}, c
    if op == "-":
        if len(args) == 1:
            return affine(("*", F(-1), args[0]))
        assert len(args) == 2
        return affine(("+", args[0], ("*", F(-1), args[1])))
    if op == "*":
        constant, nonconstant = F(1), None
        for arg in args:
            d, c = affine(arg)
            if d:
                assert nonconstant is None, "Nonlinear multiplication"
                nonconstant = d, c
            else:
                constant *= c
        if nonconstant is None:
            return {}, constant
        d, c = nonconstant
        return {k: constant * v for k, v in d.items() if constant * v}, constant * c
    if op == "/":
        assert len(args) == 2
        d, c = affine(args[0])
        e, q = affine(args[1])
        assert not e and q
        return {k: v / q for k, v in d.items()}, c / q
    raise AssertionError(("Unsupported affine operator", op))


def normalized(d, c, strict):
    d = {k: v for k, v in d.items() if v}
    denominator = 1
    for x in (*d.values(), c):
        denominator = lcm(denominator, x.denominator)
    values = [int(v * denominator) for v in (*d.values(), c)]
    common = 0
    for x in values:
        common = gcd(common, abs(x))
    scale = F(denominator, common or 1)
    return tuple(sorted((k, v * scale) for k, v in d.items())), c * scale, strict


def constraint(a, b, strict):
    d, c = affine(("-", a, b))
    return normalized(d, c, strict)


def is_boolean(node):
    return node in ("true", "false") if not isinstance(node, tuple) else node[0] in (
        "and", "or", "not", "=>", "=", "<", ">", "<=", ">=")


def conjunction(left, right):
    assert len(left) * len(right) <= 200000, "Local DNF bound exceeded"
    return [a + b for a in left for b in right]


def dnf(node, neg=False):
    if node in ("true", "false"):
        return [[]] if (node == "true") != neg else []
    assert isinstance(node, tuple), ("Unsupported Boolean atom", node)
    op, *args = node
    if op == "not":
        return dnf(args[0], not neg)
    if op in ("and", "or"):
        use_and = (op == "and") != neg
        result = [[]] if use_and else []
        for arg in args:
            branches = dnf(arg, neg)
            result = conjunction(result, branches) if use_and else result + branches
        return result
    if op == "=>":
        return dnf(("or", ("not", args[0]), args[1]), neg)
    if op == "=" and is_boolean(args[0]):
        a, b = args
        formula = ("or", ("and", a, b), ("and", ("not", a), ("not", b)))
        return dnf(formula, neg)
    if op == "=":
        a, b = args
        if neg:
            return [[constraint(a, b, True)], [constraint(b, a, True)]]
        return [[constraint(a, b, False), constraint(b, a, False)]]
    assert op in ("<", ">", "<=", ">="), ("Unsupported Boolean operator", op)
    if neg:
        op = {"<": ">=", ">": "<=", "<=": ">", ">=": "<"}[op]
    a, b = args
    if op in (">", ">="):
        a, b = b, a
    return [[constraint(a, b, op in ("<", ">"))]]


def infeasible(constraints):
    current = list(constraints)
    while True:
        merged = {}
        for coeff, c, strict in current:
            if not coeff:
                if c > 0 or (strict and c >= 0):
                    return True
                continue
            key = coeff, c
            merged[key] = merged.get(key, False) or strict
        current = [(d, c, strict) for (d, c), strict in merged.items()]
        variables = set(k for coeff, _, _ in current for k, _ in coeff)
        if not variables:
            return False
        def cost(v):
            positive = sum(dict(d).get(v, 0) > 0 for d, _, _ in current)
            negative = sum(dict(d).get(v, 0) < 0 for d, _, _ in current)
            return positive * negative, positive + negative, v
        x = min(variables, key=cost)
        positive, negative, rest = [], [], []
        for coeff, c, strict in current:
            d = dict(coeff)
            value = d.pop(x, F(0))
            if value > 0:
                positive.append((d, c, strict, value))
            elif value < 0:
                negative.append((d, c, strict, -value))
            else:
                rest.append((coeff, c, strict))
        for p, cp, sp, vp in positive:
            for n, cn, sn, vn in negative:
                d = {k: p.get(k, F(0)) / vp + n.get(k, F(0)) / vn for k in p.keys() | n.keys()}
                rest.append(normalized(d, cp / vp + cn / vn, sp or sn))
        assert len(rest) < 200000, "Local FM bound exceeded"
        current = rest


def entail(premises, conclusion):
    formula = ("and", *premises, ("not", conclusion))
    return all(infeasible(branch) for branch in dnf(formula))


def canonical(node, neg=False):
    # A stable key for asserted formulas: affine normalization and Boolean order.
    if node in ("true", "false"):
        return ("true" if (node == "true") != neg else "false",)
    op, *args = node
    if op == "not":
        return canonical(args[0], not neg)
    if op in ("and", "or"):
        actual = op if not neg else ("or" if op == "and" else "and")
        values = []
        for arg in args:
            value = canonical(arg, neg)
            if value[0] == actual:
                values.extend(value[1:])
            else:
                values.append(value)
        if actual == "or":
            if ("true",) in values:
                return ("true",)
            values = [x for x in values if x != ("false",)]
        else:
            if ("false",) in values:
                return ("false",)
            values = [x for x in values if x != ("true",)]
        if not values:
            return ("false" if actual == "or" else "true",)
        values = sorted(set(values), key=repr)
        return values[0] if len(values) == 1 else (actual, *values)
    if op == "=" and not is_boolean(args[0]):
        if neg:
            return canonical(("or", ("<", *args), (">", *args)))
        return canonical(("and", ("<=", *args), (">=", *args)))
    assert op in ("<", ">", "<=", ">=")
    one = dnf(node, neg)
    assert len(one) == len(one[0]) == 1
    return ("ineq", *one[0][0])


def check_proof(proof_text, input_text):
    roots = parse(input_text)
    assertions = [expand(node[1]) for node in roots if isinstance(node, tuple) and node[0] == "assert"]
    allowed = set(canonical(node) for node in assertions)
    raw = parse(proof_text)
    assert len(raw) == 1
    root = expand(raw[0])
    stats, memo = Counter(), {}

    def visit(node):
        key = id(node)
        if key in memo:
            return memo[key]
        assert isinstance(node, tuple) and node[0] in RULES, ("Unsupported proof rule", node[0])
        rule, *args = node
        conclusion = args[-1]
        premises = args[:-1]
        assert all(isinstance(p, tuple) and p[0] in RULES for p in premises)
        proofs = [visit(p) for p in premises]
        opened = set().union(*(support for _, support in proofs)) if proofs else set()
        if rule == "asserted":
            assert not premises and canonical(conclusion) in allowed
        elif rule == "hypothesis":
            assert not premises
            opened.add(conclusion)
        elif rule == "lemma":
            assert len(proofs) == 1 and entail([], ("=", proofs[0][0], "false"))
            discharged = {h for h in opened if entail([("not", conclusion)], h)}
            opened -= discharged
            stats["hypotheses_discharged"] += len(discharged)
        else:
            assert entail([p for p, _ in proofs], conclusion), ("Invalid local inference", rule, conclusion)
            stats["local_FM_entailments"] += 1
        stats["rule_" + rule] += 1
        memo[key] = conclusion, frozenset(opened)
        return memo[key]

    conclusion, opened = visit(root)
    assert not opened, ("Undischarged hypotheses", len(opened))
    assert entail([], ("=", conclusion, "false"))
    stats["unique_proof_nodes"] = len(memo)
    stats["input_assertions"] = len(assertions)
    return dict(stats)
