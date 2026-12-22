"""V88 positive combinations of genuine arithmetic sectors."""

from collections import Counter
from fractions import Fraction
from itertools import count
from math import comb, gcd, log, log1p

if __package__:
    from .line87 import require
    from .paired88 import channels, det, dot, multiplicity, rank, test_blocks
    from .marked88 import raw
else:
    from line87 import require
    from paired88 import channels, det, dot, multiplicity, rank, test_blocks
    from marked88 import raw


def nodes(k):
    """Fixed positive points, ordered by b/a after selection."""
    v = []
    for c in count(2):
        for a in range(1, c):
            if gcd(a, c) == 1:
                v.append((a, c-a))
                if len(v) == k:
                    return sorted(v, key=lambda x: Fraction(x[1], x[0]))


def readings(a, b, m):
    out = []
    for M, z in ((a, 2*b+a), (b, 2*a+b), (a+b, b-a)):
        vals = [M**m]
        for s in range(m):
            t = (2*s+1)*z*vals[s] - s*M*vals[s-1]
            den = M*(s+1)
            require(t % den == 0, "homogeneous recurrence")
            vals.append(t//den)
        out.append(vals)
    return out


def column(a, b, m):
    return [b**i * (a+b)**(m-i) for i in range(m+1)]


def combine(rows, w):
    return [dot(row, w) for row in rows]


def spectra(m, pts):
    vals = [readings(a, b, m) for a, b in pts]
    return [[list(r) for r in zip(*(v[j] for v in vals))] for j in range(3)]


def primitive(m, pts, w):
    cols = [column(a, b, m) for a, b in pts]
    v = combine(zip(*cols), w)
    g = gcd(*v)
    return [x//g for x in v], g


def prefix(z, d):
    return [v for cut, n in zip(z, d, strict=True) for v in cut[:n]]


def kernel(M):
    """Alternating signed maximal minors."""
    k = len(M)+1
    v = [(-1)**i * det([r[:i]+r[i+1:] for r in M]) for i in range(k)]
    g = gcd(*v)
    require(g and all(x*y < 0 for x, y in zip(v, v[1:])), "alternating weights")
    return [x//g for x in v]


def pick(m, pts, z, tally):
    k = len(pts)
    d = [(k-1+j)//3 for j in range(3)]
    y = kernel(prefix(z, d))
    b = [combine(cut, y) for cut in z]
    for j in range(3):
        require(not any(b[j][:d[j]]) and b[j][d[j]], "exact first change")
        tally["start"] += 1
    for j, r in enumerate(d):
        # Taylor coefficients of the single homogeneous power sum.
        for s in range(r+1):
            t = (0, 1, Fraction(1, 2))[j]
            v = sum(h*((1-t)*a+t*c)**(m-s)*(c-a)**s for h, (a, c) in zip(y, pts))
            require(bool(v) == (s == r), "multiplicities")
            tally["ray"] += 1
    # The first point is unequal for k >= 3, hence has no zero channel.
    big = 2+max(sum(abs(x) for x in v) for cut in z for v in cut)
    fixed = [big]+[1]*(k-1)
    a = [combine(cut, fixed) for cut in z]
    require(all(all(row) for row in a), "base is nonsingular")
    t = 1 << max(abs(x) for x in y + sum(b, [])).bit_length()
    w = [t*x+r for x, r in zip(fixed, y)]
    require(min(w) > 0, "positive coefficients")
    v, g = primitive(m, pts, w)
    for j in range(3):
        ev = [t*x+h for x, h in zip(a[j], b[j])]
        require(all(e and e % g == 0 for e in ev), "full rank and content")
        for p in (13, 17, 19, 23, 29, 31, 37, 41):
            if g % p and all(e % p for e in a[j]):
                loss = sum(multiplicity(m, i) for i, e in enumerate(ev) if e % p == 0)
                require(loss <= comb(2*m, m-d[j])**2, "modular tail")
                tally["hidden"] += 1
        if m <= 3 and k == m+1:
            test_blocks(m, j, v, [e//g for e in ev], tally)


def orders(m, table, large, tally):
    for k in sorted({3, m+1, max(3, m//2+1)}):
        pts = nodes(k)
        z = spectra(m, pts)
        for j in range(3):
            for i, (a, b) in enumerate(pts):
                values = combine(table[j], column(a, b, m))
                require(values == [v[i] for v in z[j]], "independent channels")
                tally["eval"] += 1
        if m <= (16 if large else 8):
            for a in range(k+1):
                for b in range(k-a+1):
                    require(det(prefix(z, (a, b, k-a-b))) != 0, "square evaluation")
                    tally["unisolvent"] += 1
        pick(m, pts, z, tally)


def mirror(m, large, tally):
    pts = [(1, 2), (2, 1)]
    z = spectra(m, pts)
    require(all(x and y == (-1)**i*x for i, (x, y) in enumerate(z[2])), "reflection")
    for j in (0, 1):
        v = [Fraction(x, y) for x, y in z[j]]
        require(len(set(v)) == m+1 and v == sorted(v, reverse=bool(j)), "strict ratios")
        tally["strict"] += 1
    for b in (1, 5, 9, 20, 40, 100):
        u, v = 2**b, 1
        while 6*v <= u:
            v *= 3
        w = [u+v, u-v]
        require(u < 6*v and 2*v <= u and gcd(*w) == 1, "comparable coprime weights")
        coeff, g = primitive(m, pts, w)
        require((3**m * (2**m-1)) % g == 0, "bounded content")
        for j in range(3):
            ev = combine(z[j], w)
            require(all(x and x % g == 0 for x in ev), "full reflection")
            if j == 2:
                require(all(x == 2*z[2][s][0]*(v if s % 2 else u)
                            for s, x in enumerate(ev)), "third cut")
            else:
                for p in (5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
                    bad = [i for i, x in enumerate(ev) if x % p == 0]
                    if len(bad) >= 2:
                        a, c = z[j][bad[0]]
                        h, d = z[j][bad[1]]
                        require((a*d-c*h) % p == 0, "collision primes")
            tally["pair"] += 1
            if b == 5 and m <= (4 if large else 3):
                test_blocks(m, j, coeff, [x//g for x in ev], tally)
            if m == 2 and b in (1, 5):
                a, c = [raw(x, y, m, j+1) for x, y in pts]
                t = [[(w[0]*x+w[1]*y)//g for x, y in zip(l, r)] for l, r in zip(a, c)]
                for p in (2, 3, 5, 7, 11, 13, 17, 19):
                    r = rank(t, p)
                    pred = sum(multiplicity(m, i) for i, e in enumerate(ev) if e//g % p)
                    require(1 <= r <= len(t), "primitive rank")
                    if p > 2*m:
                        require(r == pred, "large primes")
                        tally["good"] += 1
                    elif j == 2:
                        require(r == (15 if p == 2 else 1) and pred == 0,
                                "small-prime third cut")
                        tally["exception"] += 1
                    else:
                        require(r == pred == 36, "small-prime first cuts")
                        tally["small"] += 1


def constants(tally):
    # Compare log N and the finite loss coefficient without rounding.
    for m, a, b in ((16, 11, 10), (32, 6, 5), (128, 13, 10)):
        n = comb(2*m, m)**2
        w = [Fraction(multiplicity(m, s), n) for s in range(m+1)]
        tail = 3*(1-max(w))
        # log 2 exceeds the first three terms of 2 atanh(1/3).
        lower = (n.bit_length()-1)*Fraction(842, 1215)
        upper = 1+sum(x**2/2+x**3/tail for x in w)
        require(lower*b > 2*m*a*upper, "strict factor")
        tally["factor"] += 1
    # log 2 > 2/3, and log n >= floor(log_2 n) log 2.
    m = 64
    n, tail = comb(2*m, m)**2, comb(2*m, m-m//3)**2
    require(2*(n.bit_length()-1)*(n-tail) > 9*m*tail*900_000, "large family")
    tally["factor"] += 1


def report(m):
    n = comb(2*m, m)**2
    ell = m//3
    tail = comb(2*m, m-ell)**2/n
    eta = sum(-log1p(-multiplicity(m, s)/n) for s in range(m+1))
    print(m, "mirror", log(n)/(2*m*eta),
          "all points", log(n)*(1-tail)/(3*m*tail) if ell else 0)


def check_mix88(verbose=False, large=False):
    tally = Counter()
    constants(tally)
    for m in range(2, 1+(24 if large else 9)):
        orders(m, [channels(m, j) for j in range(3)], large, tally)
        mirror(m, large, tally)
    require(tally["exception"] > 0, "lost small-characteristic guard")
    if verbose:
        print(tally)
        for m in (8, 16, 32, 64, 128, 256, 512):
            report(m)
    return dict(id="NUM-MIX-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 positive mixtures, three prefix lengths, exact ranks "
                            "and small-characteristic exceptions")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_mix88(True, parser.parse_args().all_pairs))
