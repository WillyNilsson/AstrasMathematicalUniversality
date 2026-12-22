"""V88 factorial filters on actual matrices, rounded orders and ramification."""

from collections import Counter
from fractions import Fraction
from math import ceil, factorial, fsum, gcd, isclose, lcm, log, log1p, prod

if __package__:
    from .fourtest88 import primes
    from .line87 import require
    from .marked88 import diagonal, raw
    from .padding88 import quartic
    from .paired88 import rank
    from .valued88 import order, valuations
else:
    from fourtest88 import primes
    from line87 import require
    from marked88 import diagonal, raw
    from padding88 import quartic
    from paired88 import rank
    from valued88 import order, valuations


TOL = 1e-10
LOG4 = log(4)


def close(x, y):
    require(isclose(x, y, rel_tol=0, abs_tol=TOL), (x, y))


def count(n, m, q):
    # floor(8*m*q*log_4(n)), without rounding a floating point number
    return ((n**(4*m*q.numerator)).bit_length()-1)//q.denominator


def stack(rows, x):
    r = len(rows[0])
    return rows + [[x*int(i == j) for j in range(r)] for i in range(r)]


def local(p, k):
    return sum(Fraction(1, p**(2*i)) for i in k)


def cut(X, B, H, tally):
    diags = diagonal(X)
    samples, target = [], []
    for p in sorted(primes(prod(diags))):
        k = sorted(order(d, p) for d in diags)
        r = rank(X, p)
        require(k == valuations(X, p) and k.count(0) == r >= 1, "local data")
        A = local(p, k)
        target.append(log(p)*log(4/r))
        # At n = p*max(k) all later differences are zero. No enumeration to B.
        stop = p*max(k)
        require(stop <= B, "saturation before endpoint")
        active = []
        for n in range(1, stop+1):
            t = factorial(n)
            clipped = [min(i, order(t, p)) for i in k]
            if n in (1, p-1, p, stop) or p <= 5:
                require(valuations(stack(X, t), p) == clipped, "clipped diagonal")
                require(valuations(stack(X, t % H), p) == clipped, "reduced stack")
                tally["stack"] += 2
            active.append(local(p, clipped)/A)
        require(active[0] == 4/A and active[-1] == 1, "endpoints")
        require(all(y <= x for x, y in zip(active, active[1:])), "monotone loss")
        vals = [log(x) for x in active]
        integral = fsum(log1p(1/n)*x for n, x in enumerate(vals, 1))
        err = 4*(log(p)/p**2 + 1/(p**2-1))
        require(abs(integral-target[-1]) <= err + TOL, "local control")
        samples.append(vals)
        tally["prime"] += 1
    Z = [fsum(s[n] for s in samples if n < len(s))
         for n in range(max(map(len, samples), default=1))]
    total = fsum(log1p(1/n)*x for n, x in enumerate(Z, 1))
    close(total, fsum(log(n)*(x-y) for n, (x, y) in enumerate(zip(Z, Z[1:]), 2)))
    require(abs(total-fsum(target)) <= 4*(log(2)+2) + TOL, "global budget")
    tally["cut"] += 1
    return Z, total, fsum(target)/LOG4


def pair(a, b, tally):
    matrices = [raw(a, b, 1, j) for j in (1, 2, 3)]
    ds = [prod(diagonal(X)) for X in matrices]
    H, B = lcm(*ds), max(ds)
    m = ceil(log(B))
    readings = [cut(X, B, H, tally) for X in matrices]
    for q in (Fraction(3, 5), Fraction(2, 3), Fraction(1)):
        t = count(B, m, q)
        # Work in units lambda=1, g=1/2. Compare the two losses explicitly.
        C = 7
        left, right = m*log(ds[2]), m*log(C)
        for Z, total, _ in readings:
            cs = [count(n+1, m, q)-count(n, m, q) for n in range(1, len(Z)+1)]
            require(min(cs) >= 0 and sum(cs) <= t, "rank exponents")
            rounded = fsum(c*x for c, x in zip(cs, Z, strict=True))
            delta = 8*m*float(q)/LOG4*total-rounded
            require(-TOL <= delta <= Z[0]+TOL, "cumulative floor error")
            left += (fsum(c*(Z[0]-x) for c, x in zip(cs, Z, strict=True))
                     + (t-sum(cs))*Z[0])/2
            right += t*Z[0]/2
            tally["floor"] += 1
        obs = (left-right)/(4*m)
        model = log(ds[2]/C)/4-float(q)*fsum(row[2] for row in readings)
        bound = 12*float(q)*(log(2)+2)/LOG4 + 3*LOG4/(8*log(2))
        require(abs(obs-model) <= bound + TOL, "order comparison")
        tally["pair"] += 1


def field(conjugate, n):
    z, r = [], []
    for p, e, f, _, orders in quartic(conjugate, False):
        for k in orders:
            require(all(i % e == 0 for i in k), "base-field orders")
            u = [i//e for i in k]
            w = order(factorial(n), p)
            z.append(e*f*log(local(p, [min(i, w) for i in u])/local(p, u))/4)
            r.append(f*log(p)*log(4/k.count(0))/(4*LOG4))
    return fsum(z), fsum(r)


def check_ladder88(verbose=False, large=False):
    tally = Counter()
    for c in range(3, 1+(72 if large else 22)):
        for a in range(1, (c+1)//2):
            if gcd(a, c) == 1:
                pair(a, c-a, tally)
    for n in range(1, 12):
        x, y = field(False, n), field(True, n)
        close(x[0], y[0])
        require(abs(x[1]-y[1]) > 0.1, "different weighted marks")
        tally["quartic"] += 1
    X = [[1, 0], [0, 8]]
    require(valuations(stack(X, 2), 2) == [0, 1] and
            valuations(stack(X, 2 % 2), 2) == [0, 3], "insufficient modulus")
    tally["negative"] += 1
    if verbose:
        print(dict(tally))
    return dict(id="NUM-LADDER-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 factorial clipping, modular replacement, uniform "
                            "error, cumulative rounding and a ramified control")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_ladder88(True, parser.parse_args().all_pairs))
