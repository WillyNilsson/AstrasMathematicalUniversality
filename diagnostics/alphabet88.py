"""V88 partial linear readings. Exact ring, rank, pivot and obstruction tests."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, exp, fsum, gcd, log
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def cyclotomic(p, e, counts):
    # Z[T]/Phi_p(1+T^e), dense integer coefficient vectors. No rounding.
    n = e*(p-1)
    one = (1,) + (0,)*(n-1)
    z = (0,)*n
    t = (0, 1) + (0,)*(n-2)

    def add(a, b):
        return tuple(x+y for x, y in zip(a, b))

    def mul(a, b):
        v = [0]*(2*n-1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    v[i+j] += x*y
        for i in reversed(range(n, 2*n-1)):
            for j in range(p-1):
                v[i-n+e*j] -= comb(p, j+1)*v[i]
        return tuple(v[:n])

    def power(x, i):
        y = one
        for _ in range(i):
            y = mul(x, y)
        return y

    pi = power(t, e)
    root = add(one, pi)
    geom = [z]
    for j in range(p):
        geom.append(add(one, mul(root, geom[-1])))
    require(geom[-1] == z and root != one, "cyclotomic relation")
    counts["cyclotomic"] += 1
    for k in range(e+1):
        a = power(t, e-k)
        w = [mul(power(t, k), x) for x in geom[:-1]]
        for x, y in product(range(p), repeat=2):
            require(add(one, mul(a, w[x])) == power(root, x), "character at finite score")
            r = add(add(w[x], w[y]), mul(a, mul(w[x], w[y])))
            require(r == w[(x+y) % p], "integral addition")
            counts["addition"] += 1
        # The monic polynomial of the p readings gives a division-free
        # substitution for X^p. Check all coefficients by evaluating at W.
        coeffs = [one]
        for x in w:
            new = [z]*(len(coeffs)+1)
            for i, v in enumerate(coeffs):
                new[i] = add(new[i], tuple(-b for b in mul(x, v)))
                new[i+1] = add(new[i+1], v)
            coeffs = new
        require(coeffs[-1] == one, "monic")
        for x in w:
            r = z
            for v in reversed(coeffs):
                r = add(mul(r, x), v)
            require(r == z, "exact power reduction")
            counts["reduction"] += 1


def rank(cols, p):
    pivots = {}
    for c in cols:
        v = list(c)
        for j in range(len(v)):
            x = v[j]
            if x:
                if j not in pivots:
                    pivots[j] = [(y*pow(x, -1, p)) % p for y in v]
                    break
                v = [(y-x*z) % p for y, z in zip(v, pivots[j])]
    return len(pivots)


def greedy(cols, weights, p):
    keep = []
    for i in sorted(range(len(cols)), key=lambda j: -weights[j]):
        if rank([cols[j] for j in keep]+[cols[i]], p) > len(keep):
            keep.append(i)
    return keep


def minors(cols, p):
    # Maximal minors by Laplace expansion. Independent of greedy elimination.
    return [s for k in range(min(len(cols), len(cols[0]))+1)
            for s in combinations(range(len(cols)), k)
            if any(minor_det([[cols[i][j] for j in c] for i in s]) % p
                   for c in combinations(range(len(cols[0])), k))]


def check_lists(p, large, counts):
    rng = Random(88000+p)
    for it in range(90 if large else 19):
        r = 1+it % 4
        cols = [tuple(int(i == k) for i in range(r)) for k in range(r)]
        cols += [tuple(rng.randrange(p) for _ in range(r)) for _ in range(3)]
        cols += [cols[rng.randrange(len(cols))]]
        rng.shuffle(cols)
        costs = [rng.randrange(6) for _ in cols]
        anchor = min((i for i, x in enumerate(cols) if any(x)), key=lambda i: costs[i])
        indep = minors(cols, p)
        bases = [s for s in indep if len(s) == r]
        for _ in range(11):
            weights = [rng.randrange(-5, 6)-t for t in costs]
            g = greedy(cols, weights, p)
            value = max(sum(weights[i] for i in s) for s in bases)
            require(sum(weights[i] for i in g) == value, "full greedy")
            for h in range(-12, 7):
                # Compare with *all* independent sets, no threshold tie breaker.
                count = max(sum(weights[i] > h for i in s) for s in indep)
                require(sum(weights[i] > h for i in g) == count, "prefix rank")
                counts["prefix"] += 1
            base = weights[anchor]

            def v(s):
                return sum(weights[i]-base for i in s)
            deletion = max(v(s) for s in indep if anchor not in s)
            contract = max(v(s) for s in indep if anchor in s)
            pin = max(sum(weights[i] for i in s) for s in bases if anchor in s)
            require(value == pin+deletion-contract, "delete and contract correction")
            require(deletion >= contract, "pinned penalty")
            counts["pivot"] += 1
        # Test supply and prefix sandwich for arbitrary nonidentical lower and
        # upper widths. The bounds need not select the same greedy columns.
        low = [rng.randrange(4) for _ in cols]
        mid = [l+rng.randrange(3) for l in low]
        high = [l+rng.randrange(3) for l in mid]
        gl, gh = greedy(cols, low, p), greedy(cols, high, p)
        for i, c in enumerate(cols):
            better = [cols[j] for j in gh if high[j] >= high[i]]
            require(rank(better, p) == rank(better+[c], p), "upper supply")
            counts["supply"] += 1
        for h in range(9):
            k = rank([c for c, m in zip(cols, mid) if m > h], p)
            require(sum(low[i] > h for i in gl) <= k <= sum(high[i] > h for i in gh),
                    "layer bounds")
            counts["sandwich"] += 1


def minor_det(a):
    if not a:
        return 1
    return sum((-1)**i*x*minor_det([r[:i]+r[i+1:] for r in a[1:]])
               for i, x in enumerate(a[0]) if x)


def smith_bits(a):
    # Determinantal divisors, independent of the displayed row reduction.
    ds = [1]
    for k in range(1, 5):
        d = 0
        for s in combinations(a, k):
            for cols in combinations(range(4), k):
                d = gcd(d, minor_det([[r[j] for j in cols] for r in s]))
        ds.append(d)
    require(all(x > 0 and not x & (x-1) for x in ds), "binary elementary divisors")
    return [int((b//a).bit_length()-1) for a, b in zip(ds, ds[1:])]


def threshold(counts):
    for k in range(7):
        u = 2**k
        rows = []
        for i, j, b in product(range(2), repeat=3):
            rows.append([(u*x)**i*(u*y)**j*(u*(x ^ y))**b
                         for x, y in product(range(2), repeat=2)])
        costs = smith_bits(rows)
        require(costs == [0, k, k, min(2*k, k+1)], "sharp ceiling")
        require((costs[-1] < 2*k) == (k > 1), "onset above one bit")
        counts["smith"] += 1
    require(1+2*Fraction(1, 4)+Fraction(1, 8) == Fraction(13, 8) >
            (1+Fraction(1, 4))**2, "three forms over two")
    counts["smith"] += 1


def ray(lines, p, k):
    # Upper envelope on one half-line, integrated as a sum of hinges.
    # All line intersections and slope changes use rationals.
    crossings = {Fraction(0)}
    for (a, b), (c, d) in combinations(lines, 2):
        if a != c:
            t = Fraction(b-d, a-c)
            if t > 0:
                crossings.add(t)
    old = 0
    contributions = []
    for t in sorted(crossings):
        a = max(lines, key=lambda x: (x[0]*t-x[1], x[0]))[0]
        if a != old:
            require(a > old, "upper convex envelope")
            contributions.append((a-old)*log(fsum(exp(-j*k*float(t)) for j in range(p))))
            old = a
    return fsum(contributions)


def change_prime(counts):
    # A rank-two example with a zero score, parallel columns, a loop and
    # directions of both signs. The independent family is held fixed.
    cols = [(1, 0), (0, 1), (1, 1), (1, 0), (0, 0)]
    y, t = [2, -3, 5, -4, 8], [0, 1, 2, 1, 0]
    lines = {(sum(y[i] for i in s), sum(t[i] for i in s)) for s in minors(cols, 2)}
    clean = {l for l in lines if l[1] == 0}

    def f(p, k, subset=lines):
        return ray(subset, p, k) + ray({(-a, b) for a, b in subset}, p, k)

    err = 0.0
    for m, n in product((2, 3, 5, 7), repeat=2):
        for j in range(9):
            terms = [f(m, m**i)-f(m, n*m**i) for i in range(j)]
            tail = f(n, m**j)-f(n, 1, clean)
            delta = fsum(terms)+tail+log(n)/log(m)*f(m, 1, clean)-f(n, 1)
            err = max(err, abs(delta))
            bound = sum(abs(a)*log(fsum(exp(-l*m**j*b/abs(a)) for l in range(n)))
                        for a, b in zip(y, t) if b and a)
            require(-1e-11 <= tail <= bound+1e-11, "residual bound")
            require(all(x >= -1e-11 for x in terms) and abs(delta) < 1e-11, "prime conversion")
            counts["prime"] += 1
    return err


def check_alphabet88(verbose=False, large=False):
    counts = Counter()
    for p in (2, 3, 5, 7):
        cyclotomic(p, 3, counts)
        check_lists(p, large, counts)
    threshold(counts)
    err = change_prime(counts)
    if verbose:
        print(counts)
        print("maximum observed absolute error in prime conversion", err)
    return dict(id="NUM-ALPHABET-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 finite readings on linear lists, integral gates, greedy thresholds, "
                            "basis correction, sharp ceiling and change of projection law")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_alphabet88(True, parser.parse_args().all_pairs))
