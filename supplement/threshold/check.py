"""Direct proof for four players and four resources. Python 3.10+."""
from itertools import combinations, permutations, product
from collections import Counter, defaultdict

I = range(4)
J = range(3)
# Rewards use 0..3, halves 4..6. The group S includes player i.
P = {(j, i, 1 << i): j for j in I for i in I}
n = 7
for j, i, S in product(J, I, range(1, 16)):
    if S & (1 << i) and S.bit_count() >= 2:
        P[j, i, S] = n
        n += 1


def pair(j, i, h):
    return P[j, i, (1 << i) | (1 << h)]


# An edge (a,b) means a > b. The dictionary stores direct consequences.
rules = defaultdict(set)
start = [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6)]
opposite = {}
for j in J:
    start.append((j, j+4))
    opposite[j+4] = j, j+4
    for i, h in permutations(I, 2):
        a, b = pair(j, i, h), pair(j, h, i)
        opposite[a] = j, b
        if j == 0 and i < h:
            start.append((a, b))
        # Each of these comparisons is equivalent to w_ij > w_hj.
        group = {(a, j+4), (j+4, b)}
        p, q = 1 << i, 1 << h
        for S in range(16):
            if S & (p|q):
                continue
            start.append((P[j, i, S|p], P[j, i, S|p|q]))
            group.add((P[j, i, S|p|q], P[j, h, S|p|q]))
            if S:
                group.add((P[j, i, S|p], P[j, h, S|q]))
            for k in I:
                if S & (1 << k):
                    group.add((P[j, k, S|q], P[j, k, S|p]))
        for edge in group:
            rules[edge].update(group)
for a, (j, x) in opposite.items():
    for b, (k, y) in opposite.items():
        if j >= k and a != b:
            rules[a, b].add((y, x))  # y-x = (r_k-r_j)+(a-b)

# Enumerate surjections onto each initial segment of the sorted resources.
profiles = []
for m in range(1, 5):
    for s in product(range(m), repeat=4):
        S = [sum(1 << i for i in I if s[i] == j) for j in I]
        if 0 in S[:m]:
            continue
        moves = []
        for i, j in enumerate(s):
            for k in range(min(m+1, 4)):
                if k == j or (k > j and S[j].bit_count() == 1):
                    continue
                moves.append((P[k, i, S[k] | (1 << i)], P[j, i, S[j]]))
        profiles.append(moves)


def bits(mask):
    while mask:
        i = mask.bit_length() - 1
        yield i
        mask ^= 1 << i


def extend(lo, hi, stack):
    """Extend the transitive closure. Every new path uses the added edge."""
    lo, hi = lo.copy(), hi.copy()
    while stack:
        a, b = stack.pop()
        if a == b or (lo[b] >> a) & 1:
            return None, None
        if (lo[a] >> b) & 1:
            continue
        U, V = hi[a] | (1 << a), lo[b] | (1 << b)
        for u in bits(U):
            for v in bits(V & ~lo[u]):
                stack.extend(rules.get((u, v), ()))
            lo[u] |= V
        for v in bits(V):
            hi[v] |= U
    return lo, hi


def cycle(j, t):
    return tuple(pair(j, i, h) for i, h in zip(t, t[1:] + t[:1]))


cycles = [t for t in permutations(I, 3) if t[0] == min(t)]
identities = []
for j, k in combinations(J, 2):
    for u, v in product(cycles, repeat=2):
        left = cycle(j, u) + cycle(k, v)
        right = cycle(j, u[::-1]) + cycle(k, v[::-1])
        identities.append((left, sum(1 << i for i in right)))


def match(lo, left, right):
    if not left:
        return True
    candidates = lo[left[-1]] & right
    while candidates:
        bit = candidates & -candidates
        if match(lo, left[:-1], right ^ bit):
            return True
        candidates ^= bit
    return False


# Ratio tests for the two players with largest weights on A.
ratios = [[(P[1, 0, U|1], pair(0, 0, 1)), (pair(0, 1, 0), P[1, 1, U|2]),
           (P[0, 0, 13], pair(1, 0, 1)), (pair(1, 1, 0), P[0, 1, 14])]
          for U in (4, 8, 12)]
count = Counter()
used = Counter()


def visit(lo, hi, clauses):
    if lo is None:
        count['order'] += 1
        return
    pending, scores = [], Counter()
    for clause in clauses:
        if any((lo[a] >> b) & 1 for a, b in clause):
            continue
        choices = [(a, b) for a, b in clause if not ((lo[b] >> a) & 1)]
        if not choices:
            count['stable'] += 1
            return
        if len(choices) == 1:
            count['forced'] += 1
            visit(*extend(lo, hi, choices), clauses)
            return
        pending.append(choices)
        for choice in choices:
            scores[choice] += 1 << (12 - len(choices))
    if pending:
        count['split'] += 1
        x, y = max(scores, key=lambda e: (512+scores[e])*(512+scores[e[::-1]]))
        visit(*extend(lo, hi, [(x, y)]), pending)
        visit(*extend(lo, hi, [(y, x)]), pending)
        return
    for i, (L, R) in enumerate(identities):
        if all(lo[x] & R for x in L) and match(lo, L, R):
            count['triangles'] += 1
            used[i] += 1
            return
    if any(all((lo[a] >> b) & 1 for a, b in test) for test in ratios):
        count['ratios'] += 1
        return
    raise RuntimeError('Unclosed branch')


if __name__ == '__main__':
    lo, hi = extend([0]*n, [0]*n, start.copy())
    if lo is None:
        raise RuntimeError('Conflicting initial conditions')
    print('profiles', len(profiles), 'moves', sum(map(len, profiles)), 'values', n)
    visit(lo, hi, profiles)
    print('PASS', count)
    print('used', len(used), sorted(used))
