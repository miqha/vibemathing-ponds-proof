"""Finite comparison proof for two optional players. Python 3, no dependencies."""
from itertools import product
from collections import Counter


def check(same):
    trunk = ['AA', 'AC']
    upper = ['AB', 'BA', 'BC', 'BB'] if same else ['AB', 'CB', 'BB']
    lower = ['CA', 'CC', 'CB', 'BC', 'BB'] if same else ['CA', 'CC', 'BC', 'CB', 'BB']
    paths = [trunk + [s + 'u' for s in upper], trunk + [s + 'l' for s in lower]]
    nodes = paths[0] + paths[1][2:]
    bigger = {'A': 0, 'B': 0 if same else 1}
    names = {}

    def index(key):
        return names.setdefault(key, len(names))

    # A vertex of the comparison graph represents one payoff.
    def pay(c, s, i, shared):
        if c == 'C':
            return index(('p', i) if shared else 'T')
        return index((c, s, i, shared))

    def offer(s, i, c):
        return pay(c, s, i, c == s[1 - i])

    # Edge (x,y) means x <= y.
    edges = [(index(('p', i)), index('T')) for i in [0, 1]]
    for c, s, i in product('AB', nodes, [0, 1]):
        edges.append((pay(c, s, i, True), pay(c, s, i, False)))
        edges.append((pay(c, s, 1 - bigger[c], i == 1), pay(c, s, bigger[c], i == 1)))
    for path in paths:
        for s, t in zip(path, path[1:]):
            for i, f in product([0, 1], [True, False]):
                edges.append((pay('A', t, i, f), pay('A', s, i, f)))
                edges.append((pay('B', s, i, f), pay('B', t, i, f)))

    # When the weight orders agree, A has the larger ratio.
    # If low2 <= high2 then low1 <= high1 in the listed comparisons.
    implications = []
    if same:
        for (c, d), t, s, f in product(['AA', 'BB', 'AB'], nodes, nodes, [False, True]):
            implications.append((pay(d, s, 1, f), pay(c, t, 1, True),
                                 pay(d, s, 0, f), pay(c, t, 0, True)))

    def choices(s):
        for i in [0, 1]:
            for c in 'ABC':
                if c != s[i]:
                    z, = set('ABC') - {c, s[i]}
                    yield offer(s, i, s[i]), offer(s, i, c), offer(s, i, z)

    # Reachability rows as bitsets, including the vertex itself.
    graph = [1 << i for i in range(len(names))]

    def edge(g, x, y):
        for j in range(len(g)):
            if (g[j] >> x) & 1:
                g[j] |= g[y]

    for x, y in edges:
        edge(graph, x, y)

    counts = Counter()

    def visit(g, todo, strict, branch):
        if not todo:
            raise RuntimeError(('unclosed branch', branch))
        # Choose the node with the fewest potentially strict moves.
        s = min(todo, key=lambda a: sum(not ((g[y] >> x) & 1) for x, y, z in choices(a)))
        for x, y, z in choices(s):
            if (g[y] >> x) & 1:
                counts['impossible'] += 1
                continue
            h = g.copy()
            edge(h, x, y)
            edge(h, z, y)
            for a, b, u, v in implications:
                if ((h[a] >> b) & 1) and not ((h[u] >> v) & 1):
                    edge(h, u, v)
            required = strict + [(x, y)]
            if any((h[b] >> a) & 1 for a, b in required):
                counts['cycle'] += 1
                continue
            visit(h, [q for q in todo if q != s], required, branch + [(s, x, y)])
    visit(graph, nodes, [], [])
    print('same' if same else 'opposite', 'nodes', len(nodes), 'closed', sum(counts.values()),
          'of', 4**len(nodes), 'full assignments', dict(counts))


if __name__ == '__main__':
    check(False)
    check(True)
