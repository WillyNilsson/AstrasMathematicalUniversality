"""Reproducible v38 finite diagnostics. Python standard library."""
from itertools import product, combinations
from functools import lru_cache


def require(test, detail):
    if not test:
        raise AssertionError(detail)


def dimension(rows):
    pivots = {}
    for row in rows:
        while row:
            i = row.bit_length()-1
            if i not in pivots:
                pivots[i] = row
                break
            row ^= pivots[i]
    return len(pivots)


def filtration():
    simplices = {(i,): 1 for i in range(7)}
    simplices.update({(0, i): 1 for i in range(1, 7)})
    simplices.update({(1, 2): 1, (2, 3): 2, (1, 3): 3, (4, 5): 4, (5, 6): 6,
                      (1, 2, 3): 5, (0, 1, 2): 6, (0, 4, 5): 7, (0, 1, 3): 8})
    return simplices


def persistent_rank(i, j):
    # Explicit fan cycle basis. A triangle boundary is a sum of chord cycles.
    data = filtration()
    chords = sorted(t for t in data if len(t) == 2 and 0 not in t)
    z = [1 << k for k, edge in enumerate(chords) if data[edge] <= i]
    boundaries = [sum(1 << k for k, edge in enumerate(chords) if set(edge) <= set(t))
                  for t in data if len(t) == 3 and data[t] <= j]
    return dimension(z+boundaries)-dimension(boundaries)


def selective(n, query):
    bars, calls = [], []
    def new_count(i, j):
        calls.append((i, j))
        return query(i, j)-sum(a < i and b >= j for a, b in bars)
    for i in range(1, n+1):
        issued = {}
        def remaining(j):
            if j not in issued:
                issued[j] = new_count(i, j)
            return issued[j]
        for k in range(1, remaining(i)+1):
            lo, hi = i, n+1
            while hi-lo > 1:
                mid = (lo+hi)//2
                if remaining(mid) >= k:
                    lo = mid
                else:
                    hi = mid
            bars.append((i, lo))
    return sorted(bars), calls


def benchmark():
    bars, calls = selective(8, persistent_rank)
    require(len(calls) == len(set(calls)), calls)
    require(all(sum(a <= i and b >= j for a, b in bars) == persistent_rank(i, j)
                for i in range(1, 9) for j in range(i, 9)), bars)
    print('Selective intervals (inclusive):', bars)
    print('Queries:', len(calls), 'of 36', calls)
    return 36


def synthetic():
    # Include repeated intervals and empty inputs.
    from itertools import combinations_with_replacement
    pool = [(i, j) for i in range(1, 6) for j in range(i, 6)]
    count = 0
    for size in range(5):
        for bars in combinations_with_replacement(pool, size):
            got, _ = selective(5, lambda i, j: sum(a <= i and b >= j for a, b in bars))
            require(got == list(bars), bars)
            count += 1
    return count


def graph():
    edges = set()
    for i in range(5):
        edges.add(tuple(sorted((i, (i+1) % 5))))
        edges.add((i, 5+(i+1) % 5))
        edges.add((i, 5+(i-1) % 5))
        edges.add((5+i, 10))
    edges = sorted(edges)
    boxes = [[(1, 1) if i == x else (2, 2) if i == y else (1, 2)
              for x, y in edges] for i in range(11)]
    masks = []
    for mask in range(1 << 11):
        group = [i for i in range(11) if mask >> i & 1]
        feasible = all(max([boxes[i][j][0] for i in group]+[1]) <=
                       min([boxes[i][j][1] for i in group]+[2]) for j in range(len(edges)))
        independent = not any(x in group and y in group for x, y in edges)
        require(feasible == independent, group)
        if feasible:
            masks.append(mask)
    keep = [m for m in masks if not any(m != n and m & n == m for n in masks)]
    @lru_cache(None)
    def cost(q):
        if not max(q):
            return 0
        i = q.index(max(q))
        return 1+min(cost(tuple(max(0, x-((m >> j) & 1)) for j, x in enumerate(q)))
                     for m in keep if m >> i & 1)
    result = tuple(cost((k,)*11) for k in (1, 2, 3))
    require(result == (4, 6, 9) and len(keep) == 16 and len(edges) == 20, result)
    require(all(not all(e in edges for e in combinations(t, 2)) for t in combinations(range(11), 3)), 'triangle')
    print('Maximal simultaneous subsets:', len(keep), 'cover costs:', result)
    return 1 << 11


def coupled():
    # Enumerate commuting endomorphisms of binary spaces through dimension three.
    count = 0
    for dim in (1, 2, 3):
        V = range(1 << dim)
        def apply(cols, v):
            y = 0
            for i, x in enumerate(cols):
                if v >> i & 1:
                    y ^= x
            return y
        maps = [tuple(apply(cols, v) for v in V) for cols in product(V, repeat=dim)]
        visible, commuting = 0, 0
        for X, Y in product(maps, repeat=2):
            if any(X[Y[v]] != Y[X[v]] for v in V):
                continue
            commuting += 1
            boundaries = {X[X[v]] for v in V}
            boundaries = {a ^ X[Y[v]] for a in boundaries for v in V}
            boundaries = {a ^ Y[Y[v]] for a in boundaries for v in V}
            seen = any(Y[u] == X[v] == 0 and X[u] == Y[v] and X[u] not in boundaries
                       for u, v in product(V, repeat=2))
            if seen:
                require(dim == 3, (X, Y))
                visible += 1
        require(bool(visible) == (dim == 3), dim)
        print('Dimension, commuting pairs, detecting pairs:', dim, commuting, visible)
        count += commuting
    return count


def check_tests38():
    counts = [benchmark(), synthetic(), graph(), coupled()]
    print('Rank entries, synthetic barcodes, subsets, commuting pairs:', counts)
    return dict(id='NUM-TESTS-038', kind='research', status='passed',
                description='Persistence ranks, box intersections and coupled coefficients',
                cases_checked=sum(counts))


if __name__ == '__main__':
    print(check_tests38())
