"""V88 determinant thresholds, coefficient sectors and calibrated windows."""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, product
from math import comb, exp, expm1, fsum, gcd, isclose, log, prod
from random import Random

if __package__:
    from .line87 import require
    from .charged88 import carry_case
else:
    from line87 import require
    from charged88 import carry_case


def order(a, p):
    require(a != 0, "nonzero order input")
    n = 0
    while a % p == 0:
        n += 1
        a //= p
    return n


def det(a):
    if not a:
        return 1
    return sum((-1)**i * row[0]*det([r[1:] for r in a[:i]+a[i+1:]])
               for i, row in enumerate(a) if row[0])


def valuations(a, p):
    # Local elimination. Clear only the pivot unit, strip common units to
    # keep the integers short, use exact divisions throughout.
    a = [list(r) for r in a]
    out = []
    while a:
        best = min(((order(x, p), i, j) for i, row in enumerate(a)
                    for j, x in enumerate(row) if x), default=None)
        if best is None:
            break
        v, i, j = best
        out.append(v)
        r = a.pop(i)
        u = r.pop(j)//p**v
        for k, row in enumerate(a):
            b = row.pop(j)//p**v
            y = [u*w-b*z for w, z in zip(row, r)]
            g = gcd(*y)
            unit = g//p**order(g, p) if g else 1
            a[k] = [t//unit for t in y]
    return out


def pivots(rng, r, p, count):
    std = [tuple(int(i == j) for i in range(r)) for j in range(r)]
    a = [tuple(rng.randint(-3, 3)*p**rng.randrange(3) for _ in range(r))
         for _ in range(3)]
    old = std+a
    w = [rng.randint(-4, 6) for _ in old]
    u = tuple(rng.randint(-4, 4) for _ in std)
    if not any(u):
        u = std[0]
    val, g = {}, {}
    for b in combinations(range(len(old)), r):
        rows = [old[i] for i in b]
        z = det(rows)
        if not z:
            continue
        val[b] = sum(w[i] for i in b)-order(z, p)
        cuts = []
        for j, i in enumerate(b):
            d = det(rows[:j]+[u]+rows[j+1:])
            if d:
                cuts.append(w[i]+order(d, p)-order(z, p))
        g[b] = min(cuts)
    best = max(val.values())
    threshold = max(g.values())
    require(all(g[b] == threshold for b in val if val[b] == best), "all maximizing bases")
    count["basis"] += 1
    have = []
    for c in combinations(range(len(old)), r-1):
        m = det([old[i] for i in c]+[u])
        if m:
            have.append(sum(w[i] for i in c)-order(m, p))
    require(max(have) == best-threshold, "insertion by direct enumeration")
    count["basis"] += 1
    # Read the same expression via a zero-height coordinate frame.
    h = max(w)-min(w)+1
    m = [[x*p**(h+w[i]-w[r+j]) for i, x in enumerate(row)]
         for j, row in enumerate(a)]
    sig = valuations(m, p)
    require(best == sum(w[:r])+sum(max(0, h-t) for t in sig), "frame recovery")
    count["window"] += 1
    for j in range(len(sig)+1):
        mins = min(order(x, p) for b in combinations(m, j)
                   for c in combinations(range(r), j)
                   if (x := det([tuple(row[i] for i in c) for row in b])))
        require(mins == sum(sig[:j]), "Smith vs all minors")
        count["minors"] += 1


def power_rows(a, bose, top):
    # One color. For wedges, use absent coordinates to index the rows.
    table = defaultdict(list)
    std = [(1, 0), (0, 1)]
    for m in range(1+top):
        for i, j in product(range(m+1), repeat=2):
            row, col = (i, m-i), (j, m-j)
            if bose:
                z = sum(comb(j, k)*comb(m-j, i-k) *
                        a[0][0]**k * a[0][1]**(j-k) *
                        a[1][0]**(i-k) * a[1][1]**(m-j-i+k)
                        for k in range(max(0, i+j-m), min(i, j)+1))
            else:
                if max(row+col) > 1:
                    continue
                z = det([e for e, h in zip(std, row) if not h] +
                        [e for e, h in zip(a, col) if h])
            if z:
                table[m].append((row, col, z))
    return table


def exact_sectors(a, p, n, bose, top):
    tab = power_rows(a, bose, top if bose else 2)
    out = Counter()
    for degrees in product(tab, repeat=n):
        if sum(degrees) > top:
            continue
        # The degree of each color gives disjoint row and column blocks.
        blocks = defaultdict(dict)
        for word in product(*(tab[d] for d in degrees)):
            rows, cols, coeff = zip(*word)
            key = tuple(map(sum, zip(*(r+c for r, c in zip(rows, cols)))))
            sign = 1
            if not bose:
                lex = [h for i in range(4) for h, (r, c) in enumerate(zip(rows, cols))
                       if ((1-r[i]) if i < 2 else c[i-2])]
                sign = (-1)**sum(x > y for j, y in enumerate(lex) for x in lex[:j])
            blocks[key][rows, cols] = sign*prod(coeff)
        for key, block in blocks.items():
            R = sorted({i for i, j in block})
            C = sorted({j for i, j in block})
            vals = valuations([[block.get((i, j), 0) for j in C] for i in R], p)
            out[key] += sum(Fraction(1, p**s) for s in vals)
    return out


def sector_test(p, a, n, bose, count):
    top = 4 if bose else 2*n
    blocks = exact_sectors(a, p, n, bose, top)
    # Work in units of log(p). The distance and scalar rate are both one.
    diff = 2 if bose else 0
    ws = [diff, diff+1, 0, -1]
    measured = {k: v*Fraction(p)**sum(x*y for x, y in zip(k, [-ws[0], -ws[1], *ws[2:]]))
                for k, v in blocks.items()}
    dots = [[x*p**(ws[i]-ws[2+j]) for i, x in enumerate(row)] for j, row in enumerate(a)]
    orders = valuations(dots, p)
    odds = [Fraction(1, p**s) for s in orders]
    upper = prod(1/(1-x) if bose else 1+x for x in odds)**n
    require(max(measured.values()) <= upper, "all individual sector bounds")
    if not bose:
        require(max(measured.values())*(n+1)**4 >= upper, "finite wedge error")
    count["wedge" if not bose else "symmetric"] += 1
    # Entire weight at each degree, after allowing arbitrary changes of
    # basis within a site, is bounded by the sum of the split weights.
    poly = [1]+[0]*top
    for z in odds*n:
        poly = [sum(poly[m-j]*z**j for j in range(1+(m if bose else min(m, 1))))
                for m in range(top+1)]
    if not bose:
        require(sum(poly) == upper, "finite exterior partition")
    for d, v in enumerate(poly):
        here = [x for k, x in measured.items() if k[0]+k[1] == d]
        require(max(here, default=0) <= v <= sum(here), "two site partitions")
        count["degree"] += 1


def response(t, s):
    if 2*s >= t:
        return 0.
    return t*log(9*t*t/(4*(t+s)*(2*t-s)))


def simpson(t, s, n=600):
    def f(r):
        return max(0, t*min(r-1, 2-r)-s)/(r*r)

    if 2*s >= t:
        return 0.
    h = (0.5-s/t)/n
    return h/3*fsum((1 if j in (0, 2*n) else 4 if j % 2 else 2)*f(1.5+(j-n)*h)
                    for j in range(2*n+1))


def numerical(count):
    # Compute independently of the triangular reconstruction.
    mixed, reduced = carry_case(Counter())
    for i in range(12):
        t = 2*i+1
        for s in range(i+1):
            require(isclose(response(t, s), simpson(t, s), abs_tol=1.e-10, rel_tol=0.),
                    "tent integral")
            count["integral"] += 1
    for series in (mixed, reduced):
        got = []
        for i in range(max(series)+1):
            t = 2*i+1
            sensor = fsum(simpson(t, s) for s in series)
            residual = sensor - fsum(b*response(t, j) for j, b in enumerate(got))
            q = residual/response(t, i)
            got.append(round(q))
            require(abs(q-got[-1]) < 1.e-7 and got[-1] == series.count(i),
                    "recover multiplicity")
            count["recover"] += 1
    for j in range(1, 43):
        t = j/2
        diff = fsum(response(t, s) for s in mixed)-fsum(response(t, s) for s in reduced)
        require(abs(diff) < 1.e-10 if t <= 10 else diff > 1.e-6, "first distinguishing tent")
        hinge = sum(max(0, t-s) for s in mixed)-sum(max(0, t-s) for s in reduced)
        require(hinge == max(0, 1-abs(t-6)), "difference of ideal windows")
        count["profiles"] += 2
    for s in (1.e-3, 0.125, 0.5, 1., 1.5, 2.5, 4., 10.):
        # Projection tails, integrated tails, and finite truncation.
        m = 0
        while 2**m*s < 35:
            m += 1
        q = s*2**m
        tail = fsum(2**j/(exp(2**j*s)+1) for j in range(m))
        soft = fsum(log(1+exp(-2**j*s)) for j in range(m))
        require(isclose(tail+2**m/expm1(q), 1/expm1(s), rel_tol=1.e-12),
                "projection tails")
        require(isclose(soft-log(-expm1(-q)), -log(-expm1(-s)),
                        abs_tol=1.e-12, rel_tol=0.), "integrated tails")
        count["dyadic"] += 2


def check_valued88(verbose=False, large=False):
    count = Counter()
    rng = Random(880040)
    for p in (2, 3, 5):
        for r in range(1, 5):
            for _ in range(100 if large else 16):
                pivots(rng, r, p, count)
        for a in ([[1, 1], [1, 1+p]], [[p, -1], [p*p, -p]],
                  [[p, p*p], [0, -p**3]], [[1, -1], [1, p*p-1]]):
            for n in range(1, 1+(4 if large else 3)):
                for bose in (True, False):
                    sector_test(p, a, n, bose, count)
    numerical(count)
    if verbose:
        print(count)
    return dict(id="NUM-VALUED-088", kind="research", status="passed",
                cases_checked=sum(count.values()),
                description="V88 valuated bases, exterior and symmetric sectors, "
                            "p-adic minors, polynomial tents and dyadic tails")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_valued88(True, parser.parse_args().all_pairs))
