"""Exact reference implementation of online.md and binary.md.

A menu is the set of positive entries of a row. Zero disables an action.
Use integers, rational strings or Fraction objects. No complexity claim.
"""
from fractions import Fraction as F
from bisect import bisect_right
from itertools import accumulate


def rational(x):
    if isinstance(x, bool) or not isinstance(x, (int, F, str)):
        raise ValueError("use exact rationals")
    return F(x)


def _point(path, t):
    for (s, q, p), (u, a, b) in zip(path, path[1:]):
        if s <= t <= u:
            v = (t - s) / (u - s)
            return t, q + v * (a - q), p + v * (b - p)
    if path[-1][0] != t:
        raise ValueError("point outside path")
    return path[-1]


def _part(path, start, end):
    return ([_point(path, start)] + [z for z in path if start < z[0] < end]
            + ([_point(path, end)] if end > start else []))


def _cross(path, values, goal):
    if goal <= values[0]:
        return path[0][0]
    if goal >= values[-1]:
        return path[-1][0]
    j = bisect_right(values, goal)
    frac = (goal - values[j-1]) / (values[j] - values[j-1])
    return path[j-1][0] + frac * (path[j][0] - path[j-1][0])


def _put(steps, t, chosen):
    if steps and steps[-1][0] == t:
        steps.pop()
    if not steps or steps[-1][1] != chosen:
        steps.append((t, chosen))


def _selected(steps, t):
    return next(s for u, s in reversed(steps) if u <= t)


def _history(rows, lam, path):
    # Return the changes of the right-continuous set on B, including the endpoint.
    start, end = path[0][0], path[-1][0]
    if not rows:
        return [(start, frozenset())]
    a_prefix = list(accumulate((a for _, a, _ in rows), initial=F(0)))
    b_prefix = list(accumulate((b for _, _, b in rows), initial=F(0)))
    steps, prefix = [], frozenset()
    for pos, (i, a, b) in enumerate(rows):
        before, other = a_prefix[pos], b_prefix[pos]

        def d(z):
            _, q, p = z
            return lam * (q + a_prefix[-1] - before) / a - (p + other) / b

        levels = [d(z) for z in path]
        if levels[0] >= 1 + lam:
            prefix = prefix | {i}
            continue
        if not steps:
            _put(steps, start, prefix)
        if levels[-1] <= 0:
            break
        lo, hi = _cross(path, levels, F(0)), _cross(path, levels, 1 + lam)
        section = _part(path, lo, hi)
        first = d(section[0])
        smaller = rows[:pos] + rows[pos+1:]
        switch = lo if first >= 1 else None
        if first < 1:
            left = [(t, q+a, p) for t, q, p in section]
            if first > 0:
                # The artificial initial segment keeps Q constant.
                left.insert(0, (lo-1, left[0][1], left[0][2] + b*first))
            f = _history(smaller, lam, left)
            _put(steps, lo, _selected(f, lo))
            for z, (t, chosen) in enumerate(f):
                u = f[z+1][0] if z+1 < len(f) else hi
                if u <= lo:
                    continue
                x = (sum((aa for h, aa, _ in smaller if h in chosen), F(0)) - before) / a
                target = 1 + lam * x
                if t > lo:
                    _put(steps, t, chosen)
                # Compare the LEFT limit at u before taking a simultaneous jump.
                if d(_point(path, u)) >= target:
                    switch = _cross(path, levels, target)
                    assert max(t, lo) < switch <= u
                    break
        if switch is not None:
            right = [(t, q, p+b) for t, q, p in _part(path, switch, hi)]
            for t, chosen in _history(smaller, lam, right):
                _put(steps, t, chosen | {i})
        prefix = prefix | {i}
        if levels[-1] >= 1 + lam:
            _put(steps, hi, prefix)
        else:
            break
    if not steps:
        _put(steps, start, prefix)
    return steps


def pair(rewards, weights, history):
    """Sets of zero-based indices on the second resource at each input."""
    ra, rb = map(rational, rewards)
    rows = [(i, rational(a), rational(b)) for i, (a, b) in enumerate(weights)]
    if min(ra, rb) <= 0 or any(min(a, b) <= 0 for i, a, b in rows):
        raise ValueError("positive weights and rewards required")
    rows.sort(key=lambda t: t[1]/t[2])
    path, times = [], []
    for q, p in history:
        q, p = rational(q), rational(p)
        if min(q, p) < 0 or path and (q < path[-1][1] or p > path[-1][2]):
            raise ValueError("Q must be nondecreasing and P nonincreasing")
        if not path or (q, p) != path[-1][1:]:
            path.append((F(len(path)), q, p))
        times.append(path[-1][0])
    if not path:
        return []
    steps = _history(rows, rb / ra, path)
    return [_selected(steps, t) for t in times]


def solve(rewards, weights, background=(0, 0, 0)):
    """Return one profile of zero-based action indices for three binary groups."""
    r, base = list(map(rational, rewards)), list(map(rational, background))
    if len(r) != 3 or len(base) != 3 or min(r) <= 0 or min(base) < 0:
        raise ValueError("three positive rewards and three nonnegative backgrounds required")
    w = [list(map(rational, row)) for row in weights]
    groups, paths = [[] for _ in r], [[] for _ in r]
    total, x, y = [F(0)]*3, [F(0)]*3, [F(0)]*3
    profile = [None]*len(w)
    for i, row in enumerate(w):
        if len(row) != 3 or min(row) < 0 or row.count(0) not in (1, 2):
            raise ValueError("each row needs exactly one or two positive weights")
        if row.count(0) == 2:
            j = profile[i] = row.index(max(row))
            base[j] += row[j]
        else:
            j = (row.index(0)+1) % 3
            groups[j].append(i)
            total[j] += row[j]
    for _ in range(1 + sum(2**len(g)-1 for g in groups)):
        nx, ny = [F(0)]*3, [F(0)]*3
        for j, group in enumerate(groups):
            k = (j+1) % 3
            paths[j].append((base[j]+y[j-1], base[k]+total[k]-x[k]))
            chosen = pair((r[j], r[k]), [(w[i][j], w[i][k]) for i in group], paths[j])[-1]
            for h, i in enumerate(group):
                profile[i] = k if h in chosen else j
                if h in chosen:
                    nx[j] += w[i][j]
                    ny[j] += w[i][k]
            assert x[j] <= nx[j] and y[j] <= ny[j]
        if (nx, ny) == (x, y):
            return tuple(profile)
        x, y = nx, ny
    raise AssertionError("iteration exceeded the bound in binary.md")
