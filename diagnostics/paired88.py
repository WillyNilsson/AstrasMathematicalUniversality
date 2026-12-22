"""V88 linear combinations of four-leg arrays and the rank-one condition."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, gcd, log, prod

if __package__:
    from .line87 import require
    from .marked88 import raw
else:
    from line87 import require
    from marked88 import raw

# Linear in c,b in that order. Record coefficients in increasing b-degree.
B, C, A = [0, 1], [1, 0], [1, -1]
CUTS = [(A, B, C), (B, A, C), (C, [-1, 1], B)]


def mul(x, y):
    z = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        for j, b in enumerate(y):
            z[i+j] += a*b
    return z


def times(*args):
    v = [1]
    for g, j in args:
        for i in range(j):
            v = mul(v, g)
    return v


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def channels(m, cut):
    M, x, y = CUTS[cut]
    out = []
    for s in range(m+1):
        poly = [0]*(s+1)
        for i in range(s+1):
            t = times((x, s-i), (y, i))
            poly = [a+b*comb(s, i)**2 for a, b in zip(poly, t)]
        out.append(mul(times((M, m-s)), poly))
    return out


def multiplicity(m, s):
    return comb(2*m, m-s)**2-(comb(2*m, m-s-1)**2 if m>s else 0)


def direction(m, q, positive):
    h = m//2
    for w in range(1, m+3):
        v = [0]*(m+1)
        if positive:
            v[h], v[h+1] = (-1)**h, (-1)**(h+1)*w
        else:
            base = q[0]
            v[h-1], v[h+1] = base[h], base[h]*w
            v[h] = -base[h-1]-w*base[h+1]
        if all(dot(x, v) for x in q[1:]):
            return v
    raise AssertionError("all weights exceptional")


def det(a):
    # Fraction-free determinant with exact division checks.
    a = [r[:] for r in a]
    v = s = 1
    for i, row in enumerate(a):
        if not row[i]:
            for j in range(i+1, len(a)):
                if a[j][i]:
                    a[j], a[i] = row, a[j]
                    s *= -1
                    row = a[i]
                    break
            else:
                return 0
        for r in a[i+1:]:
            for j in range(i+1, len(a)):
                t = r[j]*row[i]-r[i]*row[j]
                require(t % v == 0, "integer condensation")
                r[j] = t//v
        v = row[i]
    return v*s


def rank(a, p):
    rows = {}
    for r in a:
        w = [z % p for z in r]
        for j in range(len(r)):
            if not w[j]:
                continue
            if j in rows:
                w = [(x-w[j]*y) % p for x, y in zip(w, rows[j])]
            else:
                u = pow(w[j], -1, p)
                rows[j] = [x*u % p for x in w]
                break
    return len(rows)


def reconstruct(m, J, v):
    # Apply the coefficient functional by interpolation at c=1,b=0,...,m.
    rows = []
    for j in range(m+1):
        g = [1]
        for k in range(m+1):
            if k != j:
                g = mul(g, [-k, 1])
        q = Fraction(dot(g, v), prod(j-k for k in range(m+1) if k != j))
        rows.append((q, raw(1-j, j, m, J+1)))
    n = len(rows[0][1])
    out = [[sum(q*t[i][j] for q, t in rows) for j in range(n)] for i in range(n)]
    require(all(x.denominator == 1 for r in out for x in r), "integral tensor")
    return [list(map(int, r)) for r in out]


def test_blocks(m, J, v, lam, count):
    primes = [p for p in (11, 13, 17, 19, 23, 29, 31) if p > 2*m]
    M, x, y = CUTS[J]
    N = comb(2*m, m)**2
    rs = {p: 0 for p in primes}
    delta = 1
    for s in range(m+1):
        h = m-s
        k = comb(2*m, h)*comb(2*m-h, h)
        f = [dot(times((M, h), (x, s-i), (y, i)), v) for i in range(s+1)]
        words = [set(i) for i in combinations(range(2*s), s)]
        a = [[f[len(i & j)] for j in words] for i in words]
        delta *= det(a)**k
        for p in primes:
            rs[p] += k*rank(a, p)
    e = prod(x**multiplicity(m, i) for i, x in enumerate(lam))
    require(delta == e, "characteristic-zero determinants")
    count["det"] += 1
    for p in primes:
        r = sum(multiplicity(m, i) for i, x in enumerate(lam) if x % p)
        require(rs[p] == r, "modular channels")
        count["modular"] += 1
    if m == 2:
        t = reconstruct(m, J, v)
        require(len(t) == N and abs(det(t)) == abs(e), "actual four-leg determinants")
        for p in primes:
            require(rank(t, p) == rs[p], "actual four-leg ranks")
            count["raw"] += 1


def trial(m, count, large):
    base = [(-1)**j*factorial(j)*factorial(m-j) for j in range(m+1)]
    polys = [channels(m, J) for J in range(3)]
    for s, q in enumerate(polys[0]):
        for j in range(m+1):
            v = (j+1)**2*(q[j+1] if j < m else 0)
            v += (2*j*(m-j)+m-s*(s+1))*q[j]
            v += (m-j+1)**2*(q[j-1] if j else 0)
            require(v == 0, "three-term recurrence")
            count["recurrence"] += 1
    for positive in (False, True):
        y = direction(m, polys[0], positive)
        vals = [list(map(lambda q: dot(q, base), t)) for t in polys]
        slopes = [list(map(lambda q: dot(q, y), t)) for t in polys]
        require(vals[0][0] and not any(vals[0][1:]) and all(vals[1]+vals[2]), "initial zeros")
        require(bool(slopes[0][0]) == positive and all(slopes[0][1:]), "first cut")
        require(not any(slopes[1][:m//2-1]+slopes[2][:m//2-1]), "tail only")
        count["modes"] += 3
        t = 2
        table = []
        for i in range(m+1):
            for j in range(m+1-i):
                k = m-i-j
                mon = times((A, i), (B, j), (C, k))
                v0, v1 = dot(mon, base), dot(mon, y)
                if positive:
                    require(v0*v1 >= 0, "sign matches")
                table.append((v0, v1))
        # A nonzero affine function excludes at most one power of two.
        for _ in range(len(table)+3*(m+1)+1):
            if (all(a+t*b for a, b in table) and
                    all(a+t*b for z, u in zip(vals, slopes) for a, b in zip(z, u))):
                break
            t *= 2
        else:
            raise AssertionError("all weights exceptional")
        w = [a+t*b for a, b in zip(base, y)]
        g = gcd(*w)
        w = [a//g for a in w]
        ev = [[dot(q, w) for q in z] for z in polys]
        require(all(a+t*b for a, b in table) and all(all(row) for row in ev), "full")
        require(any(w[0]*w[i+1] != w[1]*w[i] for i in range(1, m)), "not one power")
        count["support"] += 2
        if m <= (4 if large else 3):
            for J in range(3):
                test_blocks(m, J, w, ev[J], count)
    get = lambda j: comb(2*m, m-j)**2
    start = m//2-1
    N = get(0)
    require(sum(multiplicity(m, j) for j in range(start, m+1)) == get(start), "tail sum")
    count["tails"] += 1
    return N, get(start), multiplicity(m, 0)


def check_paired88(verbose=False, large=False):
    count = Counter()
    for m in range(2, 1+(24 if large else 10)):
        trial(m, count, large)
    if verbose:
        print(count)
        for m in (8, 16, 32, 64, 128):
            n, tail, first = comb(2*m, m)**2, comb(2*m, m-m//2+1)**2, multiplicity(m, 0)
            print(m, log(n)*(n-first)/(4*m*tail), log(n)*n/(m*(4*tail+2*first)))
    return dict(id="NUM-PAIRED-088", kind="research", status="passed",
                cases_checked=sum(count.values()),
                description="V88 rank-one test, three simultaneous spectra, full-support "
                            "pencils and modular ranks on signed exterior arrays")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_paired88(True, parser.parse_args().all_pairs))
