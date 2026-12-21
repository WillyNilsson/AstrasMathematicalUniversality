"""V87, two local reports in neighboring copies. See research/v87/seam.md.

All comparisons that certify bounds use integers. A floating point power
only locates a starting integer for monotone search. No random inputs.
"""

from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, prod

if __package__:
    from .line87 import require
else:
    from line87 import require


def adjacency(n):
    words = list(product(range(3), repeat=n))
    neighbors = [
        [j for j, v in enumerate(words) if all(x != y for x, y in zip(u, v))]
        for u in words
    ]
    return words, neighbors


def check_tables(neighbors, s, t, mul, expected):
    """Use a different enumeration of each neighborhood if necessary."""
    m = len(s)
    r = len(neighbors)
    incoming = [[i for i in range(r) if j in neighbors[i]] for j in range(r)]
    require(len(t) == m and all(len(a) == m for a in neighbors + incoming), "degree")
    left = [dict(zip(u, s)) for u in incoming]
    right = [dict(zip(y, t)) for y in neighbors]
    edges = [(i, j) for i in range(r) for j in neighbors[i]]
    columns = [set() for _ in edges]
    hits = 0
    for x, y in edges:
        row = set()
        for col, (u, v) in zip(columns, edges):
            p = mul[mul[x][v]][left[v][u]]
            q = mul[mul[x][v]][right[x][y]]
            if q in neighbors[p]:
                hits += 1
                require((p, q) not in row and (p, q) not in col, "repeated output")
                row.add((p, q))
                col.add((p, q))
    require(hits == r*r*expected, (hits, r, expected))
    return len(edges)**2


def check_merge(values):
    """Compare every split of the two integer budgets with the unsplit optimum."""
    m = len(values)-1
    count = 0
    for x, y in product(range(1, m+1), repeat=2):
        require(values[x][y] == values[y][x], "symmetric grid")
        for a, b in product(range(x+1), range(y+1)):
            require(values[x][y] >= values[a][b] + values[x-a][y-b], (x, y, a, b))
            count += 1
    return count


def grid(n):
    """Enumerate down-sets in the coordinate order and optimize the other side."""
    words, neighbors = adjacency(n)
    m, r = 2**n, len(words)
    pred = [
        sum(1 << (i-3**k) for k, letter in enumerate(reversed(w)) if letter)
        for i, w in enumerate(words)
    ]
    opt = [[0]*(m+1) for _ in range(m+1)]
    weights = [0]*r
    best, count = None, 0

    def visit(start, size, mask):
        nonlocal best, count
        count += 1
        total = 0
        for t, val in enumerate(sorted(weights, reverse=True)[:m], 1):
            total += val
            if total > opt[size][t]:
                opt[size][t] = total
                if size == t == m:
                    s = [i for i in range(r) if mask & (1 << i)]
                    other = sorted(range(r), key=weights.__getitem__, reverse=True)[:m]
                    best = (s, other)
        if size == m:
            return
        for j in range(start, r):
            if pred[j] & mask == pred[j]:
                for a in neighbors[j]:
                    weights[a] += 1
                visit(j+1, size+1, mask | (1 << j))
                for a in neighbors[j]:
                    weights[a] -= 1

    visit(0, 0, 0)
    require(opt[m][m] == (3, 10, 35, 116)[n-1], (n, opt[m][m]))
    require(opt[m][m]**3 * 3**n <= 2**n * m**6, "analytic bound")
    require(best is not None, "missing witness")
    index = {x: i for i, x in enumerate(words)}
    mul = [[index[tuple((a+b) % 3 for a, b in zip(x, y))] for y in words] for x in words]
    cells = check_tables(neighbors, *best, mul, opt[m][m])
    return count, check_merge(opt), cells, opt


def independent(n, opt):
    """No compression. By translation any nonempty first set can include zero."""
    words, neighbors = adjacency(n)
    r, m = len(words), 2**n
    masks = [sum(1 << j for j in row) for row in neighbors]
    count = 0
    for size in range(1, m+1):
        highest = [0]*(m+1)
        for subset in combinations(range(1, r), size-1):
            count += 1
            mask = 1 + sum(1 << j for j in subset)
            scores = sorted(((mask & k).bit_count() for k in masks), reverse=True)
            total = 0
            for t, val in enumerate(scores[:m], 1):
                total += val
                if total > highest[t]:
                    highest[t] = total
        require(highest == opt[size], (n, size, highest, opt[size]))
    require(count == sum(comb(r-1, i) for i in range(m)), "coverage")
    return count


def group_controls():
    """All allowed difference sets on the six permutations, using composition."""
    g = list(permutations(range(3)))
    r = len(g)
    mul = [[g.index(tuple(x[j] for j in y)) for y in g] for x in g]
    count = cosets = 0
    for m in range(1, r+1):
        for delta in combinations(range(r), m):
            neighbors = [sorted(row[z] for z in delta) for row in mul]
            best = max(
                (sum(j in neighbors[i] for i in s for j in t), s, t)
                for s in combinations(range(r), m) for t in combinations(range(r), m)
            )
            e, s, t = best
            stabilizer = [x for x in range(r) if all(mul[x][z] in delta for z in delta)]
            require((e == m*m) == (len(stabilizer) == m), (delta, best))
            cosets += e == m*m
            count += check_tables(neighbors, s, t, mul, e)
    require(cosets == 18, cosets)
    return count


def lower_bound():
    # The six nonzero entries are a,b,b,c,c,d, with row and column
    # sums identical up to permutation. Exponentiate all entropies.
    a, b, c, d = 17757, 8598, 890, 190
    n = a+2*b+2*c+d
    require(n == 36923, n)
    require(n**n < 2**n * prod(k**k for k in (a+b, b+c, c+d)), "marginal budget")
    require(
        (n*10**8)**n > (4*86172475)**n * prod(k**k for k in (a, b, b, c, c, d)),
        "joint entropy",
    )
    return 2


def upper_bound():
    """Cover the sorted probability triangle with certified tangent bounds."""
    scale = 10**11

    @lru_cache(maxsize=None)
    def power(k, den, a, b):
        # Return ceil(scale * (k/den) ** (a/b)).
        t = int(scale * (k/den)**(a/b))
        target, factor = k**a * scale**b, den**a
        while t**b * factor < target:
            t += 1
        while t > 0 and (t-1)**b * factor >= target:
            t -= 1
        return t

    cutoff = 4*(power(86172477, 10**8, 100, 29)-1)

    def test(vertices, den):
        # Three positive barycentre entries have common denominator 3*den.
        g = [sum(column) for column in zip(*vertices)]
        require(min(g) > 0 and sum(g) == 3*den, "barycentre")
        b = [power(i, 3*den, 71, 100) for i in g]
        for vertex in vertices:
            u, v, w = [
                -(-(a*(29*l+213*r)) // (100*l))
                for l, a, r in zip(g, b, vertex)
            ]
            if sum(power(k, scale, 100, 29) for k in (u+v, v+w, u+w)) > cutoff:
                return False
        return True

    def add(a, b):
        return tuple(x+y for x, y in zip(a, b))

    def visit(a, b, c, den, depth):
        if test((a, b, c), den):
            return 1, depth
        require(depth < 20, (a, b, c, den))
        u, v, w = add(a, b), add(b, c), add(c, a)
        sub = ((add(a, a), u, w), (u, add(b, b), v), (w, v, add(c, c)), (u, v, w))
        counts = [visit(*t, 2*den, depth+1) for t in sub]
        return 1+sum(k for k, _ in counts), max(d for _, d in counts)

    count, depth = visit((6, 0, 0), (3, 3, 0), (2, 2, 2), 6, 0)
    power.cache_clear()
    require((count, depth) == (3085, 13), (count, depth))
    return count


def check_seam(verbose=False, exhaustive=False):
    totals = [0]*3
    brute = 0
    for n in range(1, 5 if exhaustive else 4):
        ideals, splits, cells, opt = grid(n)
        if n <= (3 if exhaustive else 2):
            brute += independent(n, opt)
        totals = [x+y for x, y in zip(totals, (ideals, splits, cells))]
        if verbose:
            print(f"n={n}  optimum {opt[-1][-1]}/{4**n}, {ideals} down-sets")
    counts = {
        "down-sets": totals[0],
        "budget splits": totals[1],
        "local table inputs on the color grids": totals[2],
        "uncompressed subsets containing zero": brute,
        "local table inputs on the permutation group": group_controls(),
        "integer entropy comparisons": lower_bound(),
        "triangles visited for the norm bound": upper_bound(),
    }
    if verbose:
        for label, k in counts.items():
            print(f"{k:8}  {label}")
        print("0.86172475 < limiting success factor < 0.86172477")
    return dict(
        id="NUM-SEAM-087",
        kind="research",
        status="passed",
        cases_checked=sum(counts.values()),
        description="V87 local reversible tables, exact finite optima and rate bounds",
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--all-pairs", action="store_true", help="Extend grid and direct search by one letter"
    )
    print(check_seam(True, parser.parse_args().all_pairs))
