"""Check numerical data for Figures 1 and 2. Figure 2 uses unit rewards.
The formulas are from Appendix C. Run python3 -B check_figures.py.

Проверка двух числовых примеров. Запускать python3 -B check_figures.py.

Все награды на рис. 2 единичны. Формулы берутся из приложения C.
Проверяются данные иллюстраций, а не общие теоремы.
"""
from fractions import Fraction as R
from itertools import combinations

if not __debug__:
    raise SystemExit("Run Python without optimization. Запустите Python без оптимизации (-O, -OO).")


def edges(weights):
    """Перебираем все неупорядоченные пары, учитываем только строгие сравнения."""
    def heavier(i, k):
        return sum(a > b for a, b in zip(weights[i], weights[k])) >= 2

    return {(i, k) for i, k in combinations(range(len(weights)), 2)
            if heavier(i, k) or heavier(k, i)}


def figure_1():
    # 0..3 означают X_1..X_4, 4 и 5 означают Y и Z.
    bipartite = {(i, k) for i in range(4) for k in (4, 5)}
    for b in (2, 1):
        weights = [(3, 3, 3)] * 4 + [(2, 2, 2), (1, b, 4)]
        graph = edges(weights)
        assert graph == bipartite | ({(4, 5)} if b == 1 else set())
        assert not edges(weights[:4])
        assert all(weights[5][j] == min(w[j] for w in weights) for j in (0, 1))
        assert (weights[5][1] == weights[4][1]) == (b == 2)
        print(f"PASS 1  b={b}, 15 pairs, edges {len(graph)}, Z minimal on A,B")
        print(f"PASS 1  b={b}, проверены 15 пар, рёбер {len(graph)}, минимумы Z на A,B")


D, H, K = resources = range(3)
background = (0, 2, 1)
weights = ((3, 1, 1), (2, 1, 1), (6, 6, 1))  # X_1, X_2, Y
alpha = [sorted(col, reverse=True) for col in zip(*weights[:2])]
beta = weights[2]
n = 2


def load(j, l, m):
    return background[j] + sum(alpha[j][:l]) + m * beta[j]


def threshold(j, p):
    # F_j(1,p). При l=0 второй член минимума бесконечен.
    values = [R(load(j, 0, 1), beta[j])]
    for l, a in enumerate(alpha[j], 1):
        values.append(min(R(load(j, l, 1), beta[j]), p * R(a, beta[j])))
    return max(values)


def counts(p, y):
    """Числа мест X, если единственное место Y взято на ресурсе y."""
    return tuple(sum(load(j, l, int(j == y)) <= p * a
                     for l, a in enumerate(alpha[j], 1)) for j in resources)


def partition():
    """Строим полное разбиение [1,7/2].

    В формулах порогов и эталонных выражениях встречаются только
    константы c и прямые sp. Их взаимный порядок фиксирован между
    соседними пересечениями c/s при p>0. Для каждого X добавляем цены
    входа с обоими возможными числами мест Y. На открытом интервале
    порядок всех выражений и числа мест постоянны, поэтому достаточно
    проверить одну внутреннюю точку. Все границы проверяем отдельно.
    """
    left, right = R(1), R(7, 2)
    constants = {R(1), R(3, 2), R(4, 3), R(2)}
    slopes = {R(1, 2), R(1)}
    points = {left, right, R(2), R(5, 2), R(8, 3), R(3)}
    for j in resources:
        constants.update(R(load(j, l, 1), beta[j]) for l in range(n + 1))
        for l, a in enumerate(alpha[j], 1):
            slopes.add(R(a, beta[j]))
            points.update(R(load(j, l, m), a) for m in (0, 1))
    points.update(c / s for c in constants for s in slopes)
    return sorted(p for p in points if left <= p <= right)


def check_price(p):
    fd, fh, fk = (threshold(j, p) for j in resources)
    assert fd == max(1, min(p / 2, R(3, 2)))
    assert fh == R(4, 3)
    assert fk == max(R(2), p)
    switch = R(8, 3)
    assert (fd < fh) == (p < switch)
    assert (fd == fh) == (p == switch)
    assert max(fd, fh) < fk
    if p <= switch:
        assert counts(p, D) == (0, 0, int(p >= 2))
    if p >= switch:
        assert counts(p, H) == (2, 0, 1 + int(p >= 3))
    if 2 <= p <= switch:  # Обратный ход. Выбираем Y только между H и K.
        assert counts(p, H) == (1 + int(p >= R(5, 2)), 0, 1)


def check_profile():
    p, q = R(9, 4), R(4, 3)
    x, y = counts(p, H), (0, 1, 0)
    assert x == (1, 0, 1)
    assert threshold(D, p) == R(9, 8) < q == threshold(H, p) < threshold(K, p)
    assert R(load(D, x[D], 1), beta[D]) == R(3, 2)  # e_D
    # Обе пары неравенств для цен, без отсутствующих границ.
    for j in resources:
        l, m = x[j], y[j]
        if l:
            assert load(j, l, m) <= p * alpha[j][l - 1]
        if l < n:
            assert p * alpha[j][l] <= load(j, l + 1, m)
        if m:
            assert load(j, l, m) <= q * beta[j]
        else:
            assert q * beta[j] <= load(j, l, m + 1)

    # Независимый расчёт выплат из исходных строк игроков.
    profile = (D, K, H)
    actual = list(background)
    for w, j in zip(weights, profile):
        actual[j] += w[j]
    assert actual == [load(j, x[j], y[j]) for j in resources] == [3, 8, 2]
    for i, (w, j) in enumerate(zip(weights, profile)):
        payoff = R(w[j], actual[j])
        moves = [R(w[k], actual[k] + w[k]) for k in resources if k != j]
        assert payoff == (R(1), R(1, 2), R(3, 4))[i]
        assert payoff > max(moves) == (R(1, 3), R(2, 5), R(2, 3))[i]
    print("PASS 2  P=9/4, Q=4/3, profile (D,K,H), prices and 6 deviations checked")
    print("PASS 2  P=9/4, Q=4/3, профиль (D,K,H), проверены цены и 6 отклонений")


def figure_2():
    assert edges(weights) == {(0, 2), (1, 2)}
    cuts = partition()
    for endpoint in cuts:
        check_price(endpoint)
    for a, b in zip(cuts, cuts[1:]):
        check_price((a + b) / 2)
    print(f"PASS 2  [1,7/2], open intervals {len(cuts)-1}, endpoints {len(cuts)}")
    print(f"PASS 2  [1,7/2], открытых интервалов {len(cuts)-1}, границ {len(cuts)}")
    print("Endpoints", *cuts)
    print("Границы разбиения", *cuts)
    switch = R(8, 3)
    assert sum(counts(switch, D)) == 1 < n < 3 == sum(counts(switch, H))
    print("PASS 2  p=8/3, switch D → H, X slots change from 1 to 3")
    print("PASS 2  p=8/3, обмен D → H, число мест X меняется с 1 на 3")
    check_profile()


if __name__ == "__main__":
    figure_1()
    figure_2()
