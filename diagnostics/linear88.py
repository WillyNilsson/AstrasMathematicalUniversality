"""V88, determinant tests for the six pairs and sparse vector expansions.

Integer and rational checks only. The random choices on larger words use
a fixed seed. No numerical evaluation of a tensor price is assumed.
"""

from fractions import Fraction as Q
from itertools import product
from math import comb, prod
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


V = ((1, 0), (0, 1), (1, 1))


def cycle(x, k):
    for _ in range(k):
        x = (-x[1], x[0]-x[1])
    return x


def det(x, y):
    return x[0]*y[1]-x[1]*y[0]


def detector(extended):
    # Apply the integer matrix row to the actual product vector. Compare
    # with a test on the three symbols, then take all products up to n.
    one = {}
    for i, j, s in product(range(3), repeat=3):
        value = sum(
            V[i][a]*V[j][b]*det(V[a], cycle(V[b], s))
            for a, b in product(range(2), repeat=2)
        )
        require(abs(value) == ((i-j-s) % 3 != 0), (i, j, s))
        one[i, j, s] = value
    checked = 0
    for n in range(1, 5 if extended else 4):
        for cells in product(one, repeat=n):
            active = all((i-j-s) % 3 for i, j, s in cells)
            scalar = prod(one[key] for key in cells)
            require(scalar*scalar == active, ("sign correction", cells))
            checked += 1
    return checked


def translate(u, v, s=1):
    return tuple((i+s*j) % 3 for i, j in zip(u, v))


def check_shifts(n, shifts, proof_bound, full):
    d = list(product((1, 2), repeat=n))
    cells = {}
    for h, delta in enumerate(shifts):
        for z in d:
            cells.setdefault(translate(z, delta), []).append(h)
    keep = [[] for _ in shifts]
    for key, ids in cells.items():
        if len(ids) == 1:
            keep[ids[0]].append(key)
    valid = [h for h, a in enumerate(keep) if 2*len(a) >= len(d)]
    require(valid, "empty packing")
    if proof_bound:
        m = 3**n//(n*2**n)
        require(len(shifts) == m and len(valid)*n >= (n-2)*m, "packing size")
    checked = 0
    index = {x: j for j, x in enumerate(d)}
    for h in valid:
        # Distinguish unique points from points that merely belong
        # to different chosen subsets of overlapping translates.
        for point in keep[h]:
            hits = [j for j, delta in enumerate(shifts)
                    if all(i != k for i, k in zip(point, delta))]
            require(hits == [h], ("one-hot", n, point))
            checked += 1
        back = {index[translate(z, shifts[h], -1)] for z in keep[h]}
        # A bitwise sign flip by mask c acts on indexes as xor with c.
        # Always find a mask that covers at least half the remainder.
        todo = set(range(len(d)))
        chosen = []
        while todo:
            c = next(c for c in range(len(d))
                     if 2*sum((z ^ c) in back for z in todo) >= len(todo))
            chosen.append(c)
            todo = {z for z in todo if z ^ c not in back}
        require(len(chosen) <= n+1, ("cover", n, h))
        checked += len(d)
        if full:
            # Simulate the tag-dependent relabeling and duplicate removal.
            edge = set()
            for c in chosen:
                sign = [1 if b == 1 else -1 for b in d[c]]
                for z in keep[h]:
                    for j in product(range(3), repeat=n):
                        i = translate(j, z)
                        x = tuple(t*(a-b) % 3 for t, a, b in zip(sign, i, shifts[h]))
                        y = tuple(t*a % 3 for t, a in zip(sign, j))
                        require(all(a != b for a, b in zip(x, y)), (h, i, j))
                        edge.add((x, y))
            require(len(edge) == 6**n, ("coverage", n, h))
            checked += len(edge)
    return checked


def packs(extended):
    checked = 0
    for n in range(1, 5 if extended else 4):
        # The first bit of each displacement is nonzero. Vary all
        # remaining letters. This makes the overlapping case explicit.
        for delta in product(range(3), repeat=n-1):
            checked += check_shifts(n, [(0,)*n, (1,)+delta], False, True)
    rng = Random(8802)
    for n in range(7, 12 if extended else 9):
        m = 3**n//(n*2**n)
        shifts = [tuple(rng.randrange(3) for _ in range(n)) for _ in range(m)]
        checked += check_shifts(n, shifts, True, False)
    return checked


def expansions(extended):
    checked = 0
    for n in range(1, 6 if extended else 5):
        binary = list(product(range(2), repeat=n))
        words = list(product(range(3), repeat=n))
        basis = [[j for j in range(3) if j != i] for i in range(3)]
        for word, omitted in product(words, repeat=2):
            factors = []
            for i, o in zip(word, omitted):
                if i != o:
                    factors.append([(i, 1)])
                else:
                    # u_2=u_0+u_1, solved for the omitted vector.
                    factors.append([(j, 1 if 2 in (i, j) else -1) for j in basis[o]])
            terms = list(product(*factors))
            r = sum(i == o for i, o in zip(word, omitted))
            require(len(terms) == 2**r, "term count")
            computed = {b: 0 for b in binary}
            for term in terms:
                coeff = prod(s for _, s in term)
                active = [(0, 1) if j == 2 else (j,) for j, _ in term]
                for b in product(*active):
                    computed[b] += coeff
            for b in binary:
                require(computed[b] == prod(V[i][j] for i, j in zip(word, b)),
                        ("sparse reconstruction", word, omitted))
            checked += 1
        # Independent exact distribution of the number of omissions.
        for j in range(n+1):
            count = sum(sum(i == o for i, o in zip(words[0], a)) == j for a in words)
            require(count == comb(n, j)*2**(n-j), ("omissions", n, j))
            checked += 1
    return checked


def log_bounds(q):
    # log q = 2 atanh(t), 0<t<=1/2 for q=2,3.
    t = Q(q-1, q+1)
    n = 20
    lo = 2*sum(t**(2*i+1)/(2*i+1) for i in range(n))
    return lo, lo+2*t**(2*n+1)/((2*n+1)*(1-t*t))


def certificate():
    lo, hi = log_bounds(3)
    k, upper = log_bounds(2)
    s0, s1 = Q("0.852"), Q("0.86")
    # Refine s=sqrt(log(3)^2-log(2)^2) to ten decimal places.
    for _ in range(40):
        mid = (s0+s1)/2
        if mid**2 <= lo*lo-upper*upper:
            s0 = mid
        else:
            s1 = mid
    s1 += Q(1, 10**11)
    require(0 < upper < s0 and s0*s0 < lo*lo-upper*upper, "lower s")
    require(s1*s1 > hi*hi-k*k, "upper s")
    t, a, k0 = Q("0.132"), Q("0.9031"), Q("0.6931")
    require((1-upper/s0)**2 > 2*t*t, "t lower")
    require((1+upper/lo)/2 < a*a, "a upper")
    require(k > k0 and 19-21*a > 0, "positive term")
    p = Q(1, 2**20)
    gain = 2*t*p*((19-21*a)*k0 + (1-a)*(1-p))
    require(gain > Q(3, 10**8), "improvement")
    relay = Q("2.191441929")
    require(hi < relay and (k+s1)**2 <= (upper+s1)**2 < 2*(relay-hi)**2, "relay")
    require(relay-gain < Q("2.1914419"), "combined")
    return 8


def check_linear88(verbose=False, extended=False):
    counts = {
        "detector and signs": detector(extended),
        "unique cells, sign covers and relabeled edges": packs(extended),
        "sparse expansions and omission counts": expansions(extended),
        "rational comparisons": certificate(),
    }
    if verbose:
        print(counts)
    return dict(
        id="NUM-LINEAR-088",
        kind="research",
        status="passed",
        cases_checked=sum(counts.values()),
        description="V88 six-pair determinant, vector expansion and strict cost improvement",
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true", help="Extend finite examples")
    print(check_linear88(True, parser.parse_args().all_pairs))
