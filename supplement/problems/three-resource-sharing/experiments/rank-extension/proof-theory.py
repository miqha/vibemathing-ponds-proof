"""Check only exact linear-real-arithmetic hint clauses in a Z3 clause trace.

ArithmeticKernel(view, literal).clause(kind, args) proves that the conjunction
of the Boolean premise nodes args[1::2] is impossible over the reals. It then
returns their signed-literal negations. view(node) exposes an interned node as
a leaf string or an (operator, *child_nodes) tuple. literal(node) supplies its
signed SAT integer. The caller must check sorts, term interning, assumption
binding, Boolean propagation, the weakened/strengthened infer lines, and final
contradiction independently. This module uses no solver or floating point.

The attached multiplicities in the hints are advisory: elimination below
constructs its own nonnegative linear combinations from the premises. Equality
is a pair of weak inequalities. Disequality is an exhaustive two-branch split.
"""
from fractions import Fraction
from functools import lru_cache, reduce
from math import gcd, lcm
import re


def linear_sum(left, right, multiplier=1):
    out = left.copy()
    for name, coeff in right.items():
        value = out.get(name, 0) + multiplier * coeff
        if value:
            out[name] = value
        elif name in out:
            del out[name]
    return out


def positive_normalize(poly):
    """Represent a polynomial up to multiplication by a positive rational."""
    if not poly:
        return ()
    den = reduce(lcm, (q.denominator for q in poly.values()), 1)
    terms = [(k, int(den * v)) for k, v in poly.items() if v]
    div = reduce(gcd, (abs(v) for _, v in terms), 0)
    return tuple(sorted((k, v // div) for k, v in terms))


def contradictory(rows):
    """A row (P, strict) means P>=0 or P>0. Eliminate over the reals."""
    while True:
        compact = {}
        for poly, strict in rows:
            if not any(name for name in poly):
                const = poly.get('', 0)
                if const < 0 or (const == 0 and strict):
                    return True
                continue
            key = positive_normalize(poly)
            compact[key] = strict or compact.get(key, False)
        if not compact:
            return False
        rows = [(dict(terms), strict) for terms, strict in compact.items()]
        count = {}
        for poly, _ in rows:
            for name, value in poly.items():
                if name:
                    counts = count.setdefault(name, [0, 0])
                    counts[value > 0] += 1
        pivot = min(count, key=lambda x: (count[x][0] * count[x][1], x))
        positive, negative, keep = [], [], []
        for poly, strict in rows:
            k = poly.get(pivot, 0)
            if k > 0:
                positive.append((k, poly, strict))
            elif k < 0:
                negative.append((-k, poly, strict))
            else:
                keep.append((poly, strict))
        if len(positive) * len(negative) + len(keep) > 12000:
            raise ValueError('exact elimination width exceeded')
        for a, pp, stp in positive:
            for b, pn, stn in negative:
                d = gcd(a, b)
                scaled_p = {k: v * (b // d) for k, v in pp.items()}
                keep.append((linear_sum(scaled_p, pn, a // d), stp or stn))
        rows = keep


class ArithmeticKernel:
    def __init__(self, view, literal):
        self.view = view
        self.literal = literal
        self.affine = lru_cache(maxsize=None)(self._affine)
        self.predicate = lru_cache(maxsize=None)(self._predicate)

    def _affine(self, node):
        term = self.view(node)
        if isinstance(term, str):
            if re.fullmatch(r'[0-9]+(?:\.[0-9]+)?', term):
                n = Fraction(term)
                return {'': n} if n else {}
            if re.fullmatch(r'(?:t[0-9]+|x_[0-9]+_[0-9]+_[0-9]+)', term):
                return {term: 1}
            raise ValueError(f'unsupported real leaf {term!r}')
        op, *args = term
        pp = [self.affine(i) for i in args]
        if op == '+' and pp:
            return reduce(linear_sum, pp, {})
        if op == '-' and pp:
            if len(pp) == 1:
                return {k: -v for k, v in pp[0].items()}
            return reduce(lambda a, b: linear_sum(a, b, -1), pp[1:], pp[0])
        if op == '*' and pp:
            scalar = 1
            pol = None
            for p in pp:
                if any(p):
                    if pol is not None:
                        raise ValueError('nonlinear term')
                    pol = p
                else:
                    scalar *= p.get('', 0)
            if pol is None:
                return {'': scalar} if scalar else {}
            return {k: scalar * v for k, v in pol.items() if scalar * v}
        if op == '/' and len(pp) == 2 and not any(pp[1]) and pp[1].get('', 0):
            return {k: Fraction(v) / pp[1][''] for k, v in pp[0].items()}
        raise ValueError(f'unsupported arithmetic operator {op!r}')

    def _predicate(self, node):
        # Produce rows for a conjunction or the two alternatives for !=.
        term = self.view(node)
        positive = True
        while not isinstance(term, str) and term[0] == 'not' and len(term) == 2:
            positive = not positive
            term = self.view(term[1])
        if isinstance(term, str) or len(term) != 3:
            raise ValueError('expected a binary real comparison')
        op, lhs, rhs = term
        if op not in ('>=', '<=', '<', '>', '='):
            raise ValueError('unsupported arithmetic premise')
        p = linear_sum(self.affine(lhs), self.affine(rhs), -1)
        minus = {k: -v for k, v in p.items()}
        if op == '=':
            if positive:
                return (((p, False), (minus, False)),)
            return (((p, True),), ((minus, True),))
        if not positive:
            op = {'>': '<=', '<': '>=', '>=': '<', '<=': '>'}[op]
        polynomial = p if op in ('>', '>=') else minus
        strict = op in ('<', '>')
        return (((polynomial, strict),),)

    def clause(self, kind, args):
        if kind not in ('farkas', 'bound', 'implied-eq') or not args or len(args) % 2:
            raise ValueError('unsupported hint or malformed arity')
        rows = [[]]
        for premise in args[1::2]:
            choices = self.predicate(premise)
            if len(rows) * len(choices) > 64:
                raise ValueError('too many disequality branches')
            rows = [base + list(extra) for base in rows for extra in choices]
        if not all(contradictory(branch) for branch in rows):
            raise ValueError(f'{kind} premises jointly satisfiable')
        return tuple(-self.literal(p) for p in args[1::2])


def arithmetic_clause(kind, args, view, literal):
    return ArithmeticKernel(view, literal).clause(kind, args)
