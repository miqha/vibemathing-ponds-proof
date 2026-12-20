"""Check of Section 4. Player order x,y,z,h,p_C,p_D.
Проверка § 4. Порядок игроков x,y,z,h,p_C,p_D."""
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise SystemExit('Run without -O. Запустите без -O.')
# Rewards and weights are scaled by 100 and 10^20, respectively.
# Награды и веса умножены соответственно на 100 и 10^20.
u, e = 10**20, 10**12
r = (100, 212, 135, 220)
w = ((100*u, 9*u//10, e, e), (e, u, u, e), (u, e, 3*u//25, e),
     (e, 21*u//20, e, u), (1, 1, u//5, 1), (1, 1, 1, u))


def pay(s, i):
    j = s[i]
    return Q(r[j]*w[i][j], 100*sum(v[j] for a, v in zip(s, w) if a == j))


def rows():
    for s in product(range(4), repeat=6):
        best = max(pay(s[:i]+(k,)+s[i+1:], i)-pay(s, i)
                   for i, j in enumerate(s) for k in range(4) if j != k)
        assert best > 0, s
        yield best, ''.join('ABCD'[j] for j in s)


def table(profile, i, move, before, after):
    s = tuple(map('ABCD'.index, profile))
    v = s[:i]+('ABCD'.index(move),)+s[i+1:]
    a, b = pay(s, i), pay(v, i)
    assert a == before < after == b
    print(profile, 'xyzh'[i], profile[i]+'->'+move, a, b, 'gain', b-a)


if __name__ == '__main__':
    data = list(rows())
    worst = min(x for x, _ in data)
    assert len(data) == 4096 and worst == Q(2, 475)
    print('PASS', len(data), 'profiles,', len(data)*18, 'moves, minimum', worst)
    print('Minimizers', [s for q, s in data if q == worst])
    b = Q(53, 25)
    table('ABCDCD', 0, 'B', 1, b*Q(9, 19))
    table('ABCBCD', 3, 'D', b*Q(21, 41), Q(11, 10))
    table('BCADCD', 3, 'B', Q(11, 10), b*Q(7, 13))
    table('BCABCD', 0, 'A', b*Q(6, 13), Q(100, 101))
