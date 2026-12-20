"""Check the EUF-labelled theory clauses in the five-player secant trace.

For each euf proof, the Boolean arguments are a conjunction of signed,
affine real equalities claimed inconsistent. This kernel proves that claim
using exact rational Gaussian elimination. It checks no other trace rule,
the final contradiction, the game encoding, or the source assertions.
"""

from fractions import Fraction
import re


_VARIABLES = tuple(f"t{j}" for j in range(3)) + tuple(
    f"x_{j}_{i}_{h}" for j in range(3) for i in range(3)
    for h in range(3) if h != i
)
_INDEX = {symbol: index for index, symbol in enumerate(_VARIABLES)}
_CONSTANT = len(_VARIABLES)
_NUMERAL = re.compile(r"[0-9]+(?:\.[0-9]+)?\Z")


class EufKernel:
    def __init__(self, view, literal):
        self.view = view
        self.literal = literal
        self.terms = {}

    def _affine(self, node):
        if node in self.terms:
            return self.terms[node]
        expr = self.view(node)
        if isinstance(expr, str):
            vector = [Fraction(0)] * (_CONSTANT + 1)
            if expr in _INDEX:
                vector[_INDEX[expr]] = Fraction(1)
            elif _NUMERAL.fullmatch(expr):
                vector[_CONSTANT] = Fraction(expr)
            else:
                raise ValueError(f"unsupported EUF arithmetic symbol {expr!r}")
        else:
            op, *args = expr
            terms = [self._affine(arg) for arg in args]
            if op == '+' and terms:
                vector = [sum(coords) for coords in zip(*terms)]
            elif op == '-' and len(terms) == 1:
                vector = [-val for val in terms[0]]
            elif op == '-' and len(terms) == 2:
                vector = [a-b for a,b in zip(*terms)]
            elif op == '*' and len(terms) == 2:
                left, right = terms
                if any(left[:_CONSTANT]):
                    left, right = right, left
                if any(left[:_CONSTANT]):
                    raise ValueError("nonlinear EUF arithmetic")
                vector = [left[_CONSTANT]*val for val in right]
            else:
                raise ValueError(f"unsupported EUF arithmetic operator {op!r}")
        self.terms[node] = tuple(vector)
        return self.terms[node]

    @staticmethod
    def _reduce(row, basis):
        for pivot in sorted(basis):
            multiple = row[pivot]
            if multiple:
                row = [v-multiple*b for v,b in zip(row,basis[pivot])]
        return row

    def clause(self, args):
        """Return a globally valid disjunction, or reject without any root facts."""
        literals = []
        equalities = []
        disequalities = []
        for node in args:
            expr = self.view(node)
            if isinstance(expr, str):
                raise ValueError("expected equality literal or EUF proof annotation")
            if expr[0] in ('cc', 'comm'):
                if len(expr) != 2:
                    raise ValueError("malformed EUF annotation")
                annotation = self.view(expr[1])
                if isinstance(annotation, str) or len(annotation) != 3 or annotation[0] != '=':
                    raise ValueError("expected single equality in EUF annotation")
                # This is a proof annotation, never an equality premise.
                continue
            negative = expr[0] == 'not'
            if negative:
                if len(expr) != 2:
                    raise ValueError("malformed EUF negation")
                expr = self.view(expr[1])
            if isinstance(expr, str) or len(expr) != 3 or expr[0] != '=':
                raise ValueError("EUF premise is not a signed affine equality")
            left, right = self._affine(expr[1]), self._affine(expr[2])
            equation = [a-b for a,b in zip(left,right)]
            (disequalities if negative else equalities).append(equation)
            literals.append(-self.literal(node))

        # Every row in the basis is forced to vanish under the positive
        # equality premises. The last coordinate is the affine constant.
        basis = {}
        for row in equalities:
            reduced = self._reduce(row, basis)
            pivot = next((i for i, value in enumerate(reduced) if value), None)
            if pivot == _CONSTANT:
                return frozenset(literals)
            if pivot is not None:
                basis[pivot] = [value/reduced[pivot] for value in reduced]
        if any(not any(self._reduce(row, basis)) for row in disequalities):
            return frozenset(literals)
        raise ValueError("EUF clause has no affine equality contradiction")
