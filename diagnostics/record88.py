"""V88 full records from two-site prices, and exact modules of integral rows."""

from collections import Counter
from itertools import combinations, product
from math import exp, fsum, gcd, isqrt, log, log1p, prod

if __package__:
    from .line87 import require
    from .alphabet88 import minor_det
    from .quadratic88 import four
else:
    from line87 import require
    from alphabet88 import minor_det
    from quadratic88 import four


def primes(n):
    v = []
    x = 2
    while len(v) < n:
        if all(x % p for p in v if p <= isqrt(x)):
            v.append(x)
        x += 1
    return v


def soft(b, logs):
    logs = tuple(logs)
    h = max(logs)
    return h+b*log(fsum(exp((z-h)/b) for z in logs))


def local_finite(s, p, rate):
    if not s:
        return float("-inf")
    j = 0
    while s % p == 0:
        s //= p
        j += 1
    return -j*rate*log(p)


def diagonal(t, rate, d, counts):
    # Compute actual Smith and singular values for a rectangular
    # diagonal map. Zero columns test the nonzero geometric slope term.
    h, u = d*log(sum(x != 0 for x in t)), d*log(len(t))
    b = d+rate/2
    arch = soft(b, [rate*log(x) for x in t if x])-h
    pp = primes(194)
    finite = [[local_finite(x, p, rate) for x in t] for p in pp]
    trunc = [soft(d, a)-h for a in finite]
    full = arch+fsum(trunc)
    require(full >= -1e-11, "two-site product")
    worst = 0.0
    observed = {}
    for m in (0, 1, 2, 4, 8, 16, 48, 96, 193):
        k = m+1
        D = prod(pp[:m])
        C = 2*D+1
        # Work after removing the C^k scalar at infinity. The rows for
        # different columns are orthogonal, of norm hypot((D/C)^k,x).
        a = -k*log(2+1/D)
        val = [rate*(log(x)+0.5*log1p(exp(2*a)/(x*x))) if x else rate*a for x in t]
        # At p | D the invariant factors are the gcd of the two entries
        # in each column, since the nonzero rows are disjoint.
        terms = [soft(d, (max(-rate*k*log(p), z) for z in vals))-u
                 for p, vals in zip(pp[:m], finite)]
        L = soft(b, val)-u+fsum(terms)
        observed[m] = L
        exact = arch+fsum(trunc[:m])
        corrected = L+k*(u-h)
        bound_b = 1+d+rate
        c = u+rate*log(len(t))/2+rate*log(next(x for x in t if x))
        bound = k*bound_b*exp((c-rate*k*log(2))/bound_b)
        require(-1e-10 <= corrected-exact <= bound+1e-10, "finite bound")
        require(L+rate*k*log(C) >= rate*log(len(t))/2-1e-10, "raw margin")
        require(full <= corrected+1e-10, "corrected upper estimate")
        counts["partial"] += 1
        if m > 48:
            worst = max(worst, abs(corrected-full))
    ie = abs((2*observed[96]-observed[193])-full)
    require(ie < 1e-10 and worst < 1e-10, ("intercept", t, rate, d, ie, worst))
    counts["intercept"] += 1
    return max(ie, worst)


def determinantal_divisor(a):
    # Full column rank. Absolute lattice index from maximal minors.
    return gcd(*(minor_det(s) for s in combinations(a, len(a[0]))))


def row_data(counts, large):
    for D in range(1, 21 if large else 9):
        scales = (1, *four(D*D-1))
        require(sum(x*x for x in scales) == D*D, "integer isometry")
        for a, b in product(range(1, D+1), repeat=2):
            if D % a or D % b:
                continue
            for x, y in product((-1, 0, 1, 2, 3), repeat=2):
                M = [(a, 0), (0, b)]
                V = M+[(x*j, y*j) for j in scales]
                W = M+[(x*D, y*D)]
                require(all(sum(c[i]*c[j] for c in V) == sum(c[i]*c[j] for c in W)
                            for i, j in product(range(2), repeat=2)), "Gram")
                iv = determinantal_divisor(V)
                iw = determinantal_divisor(W)
                order = next(k for k in range(1, D+1) if k*x % a == 0 and k*y % b == 0)
                require(iw == a*b == iv*order, "finite obstruction size")
                require((iv == iw) == (x % a == 0 and y % b == 0), "integral readout")
                counts["row"] += 1
    for p in (2, 3, 5):
        for exps in product(range(4), repeat=2):
            a, b = [p**e for e in exps]
            M = [(a, 0), (0, b)]
            index = [determinantal_divisor(M+[(p**j, 0), (0, p**j)]) for j in range(4)]
            for j in range(1, 4):
                require(index[j] == index[j-1]*p**sum(e >= j for e in exps), "cyclic lengths")
                counts["length"] += 1


def family(counts):
    # A hypothetical finite collection of margins with a tie in geometry.
    # This control is numerical data, not an assertion that such witnesses exist.
    data = [(5, 1), (3, 19), (5, 4), (2, 0)]
    obs = [max(a-(9-h)*(m+1) for h, a in data) for m in range(48)]
    require(2*obs[19]-obs[39] == 4 < 19 and 2*obs[2]-obs[5] == 19, "changed optimizer")
    counts["control"] += 1
    for n in range(1, 20):
        # A failed comparison can have nonnegative raw marginals.
        late = [max(-1, n-k) for k in range(20+n)]
        raw = [a+3*(k+1)+2**(-k) for k, a in enumerate(late)]
        require(all(x > 0 for x in raw), "raw test alone")
        require(all(x-3*(k+1) < 0 for k, x in enumerate(raw) if k > n), "eventual detection")
        counts["control"] += 1


def check_record88(verbose=False, large=False):
    counts = Counter()
    samples = [(1,), (2, 0), (1, 2, 3), (0, 5, 0, 7), (0, 9, 6), (11, 0, 33)]
    worst = max(diagonal(t, r, d, counts) for t, r, d in
                product(samples, (1.0, 2.0), (0.25, 0.75, 1.25)))
    row_data(counts, large)
    family(counts)
    if verbose:
        print(counts)
        print("max absolute error on margins at the last two levels and intercept", worst)
    return dict(id="NUM-RECORD-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 full-record growth and intercept, exact balanced row modules, "
                            "elementary divisors and changing maximizers")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_record88(True, parser.parse_args().all_pairs))
