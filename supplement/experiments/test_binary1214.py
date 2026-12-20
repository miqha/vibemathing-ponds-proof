"""Independent direct checks for the binary construction. Run via unittest discover."""
import random
import unittest
from fractions import Fraction as F
from itertools import product
from tie1214.binary_solver import pair, solve


def verify(r, w, base, s):
    if len(s) != len(w) or any(row[j] <= 0 for row, j in zip(w, s)):
        raise AssertionError("profile outside menus")
    load = [z + sum(row[j] for row, a in zip(w, s) if a == j)
            for j, z in enumerate(base)]
    for i, (row, j) in enumerate(zip(w, s)):
        for k, v in enumerate(row):
            if k != j and v > 0 and r[j]*row[j]*(load[k]+v) < r[k]*v*load[j]:
                raise AssertionError((i, j, k, r, w, base, s))


class BinaryConstruction(unittest.TestCase):
    def trajectory(self, r, w, path):
        out = pair(r, w, path)
        self.assertEqual(len(path), len(out))
        last = (0, 0)
        for t, chosen in enumerate(out):
            self.assertEqual(chosen, pair(r, w, path[:t+1])[-1])
            current = tuple(sum(w[i][j] for i in chosen) for j in (0, 1))
            self.assertTrue(all(x <= y for x, y in zip(last, current)))
            last = current
            verify(r, w, path[t], tuple(int(i in chosen) for i in range(len(w))))

    def test_exact_ties(self):
        for r in ((1, 1), (2, 1), (1, 2)):
            for w in product(((1, 1), (1, 2), (2, 1), (2, 2)), repeat=3):
                self.trajectory(r, w, [(0, 6), (0, 2), (1, 1), (1, 1), (3, 0), (7, 0)])

    def test_adaptive(self):
        rng = random.Random(1214)
        for _ in range(120):
            r = [rng.randint(1, 9) for _ in range(2)]
            w = [[F(rng.randint(1, 10), rng.randint(1, 4)) for _ in r]
                 for _ in range(rng.randrange(1, 8))]
            path = [(rng.randint(0, 5), rng.randint(4, 10))]
            for t in range(4):
                ans = pair(r, w, path)[-1]
                q, p = path[-1]
                path.append((q + F(len(ans)+1, 3), max(0, p-F(len(w)-len(ans), 3))))
            self.trajectory(r, w, path)

    def test_groups(self):
        rng = random.Random(106)
        for _ in range(500):
            r = [rng.randint(1, 7) for _ in range(3)]
            b = [rng.randint(0, 5) for _ in r]
            w = []
            for i in range(rng.randint(1, 14)):
                row = [rng.randint(1, 6) for _ in r]
                row[rng.randrange(3)] = 0
                if rng.randrange(5) == 0:
                    row[rng.randrange(3)] = 0
                w.append(row)
            verify(r, w, b, solve(r, w, b))

    def test_limits(self):
        self.assertEqual(solve((1, 1, 1), []), ())
        self.assertEqual(solve((1, 1, 1), [(0, "2/3", 0)]), (1,))
        with self.assertRaises(ValueError):
            solve((1, 2, 3), [(1, 1, 1)])
        with self.assertRaises(ValueError):
            pair((1, 1), [(1, 1)], [(1, 2), (0, 3)])
