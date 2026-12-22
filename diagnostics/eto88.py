"""V88, Eto's pair sum. Exact rational and binary orbit controls."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def w(x, y, k, l):
    return int(x == k and y == l) + int(x == l and y == k)


def rank(rows):
    a = [list(map(Q, row)) for row in rows]
    r = 0
    for j in range(len(a[0])):
        p = next((i for i in range(r, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[r], a[p] = a[p], a[r]
        for i in range(r+1, len(a)):
            if a[i][j]:
                c = a[i][j] / a[r][j]
                a[i] = [x-c*y for x, y in zip(a[i], a[r])]
        r += 1
    return r


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def direct(p, q, c, d):
    letters = range(len(p))
    return [[sum(p[x]*q[y]*(r[x]*s[y]+r[y]*s[x])
                 for x in letters for y in letters) for s in d] for r in c]


def det(m):
    return wedge(*m)


def wedge(p, q):
    return p[0]*q[1]-p[1]*q[0]


def check_binary(p, q, r, s, c, d):
    x, y, z, t = [direct(a, b, c, d) for a, b in ((p, q), (r, s), (p, s), (r, q))]
    total = [[i+j for i, j in zip(row, col)] for row, col in zip(z, t)]
    scale = -det(c)*det(d)
    a, b = scale*wedge(p, q)*wedge(r, s), scale*wedge(p, s)*wedge(r, q)
    require(a*a == det(x)*det(y) and b*b == det(z)*det(t), "squared products")
    require(det(total)-det(z)-det(t) == 4*a-2*b, "mixed determinant with sign")


def mixed(n, tally):
    pairs = list(product(range(n), repeat=2))
    entangled = []
    for k, u in pairs:
        row = []
        for l, v in pairs:
            val = sum(w(x, y, k, l)*w(x, y, u, v) for x, y in pairs)
            require(val == 2*((k == u and l == v)+(k == v and l == u)), "mixed slice")
            row.append(val)
            tally["entangled entries"] += 1
        entangled.append(row)
    require(rank(entangled) == n*n, "entangled slice is full rank")
    tally["entangled rank"] += 1
    # Restrict first horizontal letter to zero, leave the tail entangled.
    for seed in range(3):
        v = {(x, y): (x-2*y+seed)**2-1 for x, y in pairs}
        u = {(x, y): 2*x-y+seed for x, y in pairs}
        rows = [[sum(u[0, a]*v[x, b]*w(0, x, k, l)*w(a, b, i, j)
                     for a, x, b in product(range(n), repeat=3))
                 for l, j in pairs] for k, i in pairs]
        require(rank(rows) <= 2*n, "one constrained letter")
        tally["constrained rank"] += 1


def check_eto88(verbose=False, large=False):
    tally = Counter()
    rng = Random(880257)

    def row(n):
        return [Q(rng.randrange(-4, 5), rng.randrange(1, 6)) for _ in range(n)]

    for _ in range(96 if large else 16):
        n = rng.randrange(2, 6)
        p, q = row(n), row(n)
        c, d = [row(n) for _ in range(4)], [row(n) for _ in range(3)]
        u = direct(p, q, c, d)
        require(u == [[dot(r, p)*dot(s, q) + dot(r, q)*dot(s, p) for s in d] for r in c],
                "sum over two independent letters")
        require(rank(u) <= 2, "arbitrary rational rectangular maps")
        tally["rectangular"] += 1
    for _ in range(1024 if large else 96):
        check_binary(*(row(2) for _ in range(4)), [row(2), row(2)], [row(2), row(2)])
        tally["binary rational"] += 1
    for i, j, k, l in product(range(2), repeat=4):
        t = w(i, 1-j, k, 1-l)
        require(t == int(i == j and k == l)+2*int((i, j, k, l) in ((0, 1, 0, 1), (1, 0, 1, 0))),
                "actual permutation and error")
        tally["swapped"] += 1
    for n in range(2, 7 if large else 5):
        mixed(n, tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-ETO-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 rank-two slice, sharp binary determinants, "
                            "two-copy entanglement and constrained slices")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_eto88(True, parser.parse_args().all_pairs))
