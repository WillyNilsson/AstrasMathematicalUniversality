"""V88 simultaneous matching and a growing local obstruction on the marked input."""

from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import ceil, factorial, fsum, gcd, isclose, isqrt, log, log1p
from random import Random

if __package__:
    from .ladder88 import count, local
    from .line87 import require
    from .marked88 import raw
    from .valued88 import order, valuations
else:
    from ladder88 import count, local
    from line87 import require
    from marked88 import raw
    from valued88 import order, valuations


def weights(n):
    r = n*n-1
    pairs = {}
    for a in range(isqrt(r)+1):
        for b in range(isqrt(r-a*a)+1):
            pairs[a*a+b*b] = a, b
    x = next(x for x in pairs if r-x in pairs)
    z = (0, 1, *pairs[x], *pairs[r-x])
    return tuple(i for t in z for i in (n+t, n-t))


def gram(X):
    return tuple(sum(r[i].conjugate()*r[j] for r in X)
                 for i in range(len(X[0])) for j in range(len(X[0])))


def enlarge(a, X):
    return [tuple(u*x for x in row) for u in a for row in X]


def index(X):
    return gcd(*(abs(x*v-u*y) for (x, y), (u, v) in combinations(X, 2)))


def match(X, Y, D, tally, integer):
    v, w = weights(D), tuple(D*j for j in weights(1))
    A = enlarge(v, X)+enlarge(w, Y)
    B = enlarge(w, X)+enlarge(v, Y)
    require(gram(A) == gram(B), "all inner products")
    for d in (1, 2, 3):
        require(isclose(fsum(abs(i)**d for x in A for i in x),
                        fsum(abs(i)**d for y in B for i in y), rel_tol=1e-13, abs_tol=0),
                "entry moments")
    tally["gram"] += 1
    tally["moment"] += 3
    if integer:
        for old, new in ((X, A), (Y, B)):
            # Full rank two. Same index as the union proves equality.
            require(index(old) == index(new) == index(old+new) > 0, "row lattices")
            tally["lattice"] += 1
            for p in (2, 3, 5, 7):
                require(valuations(old, p) == valuations(new, p), "finite prices")
                tally["finite"] += 1


def local_three(k, q, C, tally):
    c = 3**k
    Xs = [raw(1, c-1, 1, j) for j in (1, 2, 3)]
    data = [valuations(X, 3) for X in Xs]
    require(data == [[0]*4, [0]*4, [0, k, k, k]], "active cut at three")
    B = max(2*c-1, (c-1)**3*(c+1), c**3*(c-2))
    m, ell = ceil(log(B)), log(3)
    # lambda=1, g=1/2. All subsequent contributions vanish at 3.
    A, z = local(3, data[2]), []
    for n in range(1, 3*k+1):
        e = min(order(factorial(n), 3), k)
        z.append(log(local(3, [0, e, e, e])/A)/2)
    require(z[-1] == 0, "ends at zero")
    t = count(B, m, q)
    cs = [count(n+1, m, q)-count(n, m, q) for n in range(1, 3*k)]
    lhs = m*sum(data[2])*ell+fsum(x*(z[0]-y) for x, y in zip(cs, z[:-1], strict=True))
    lhs += (t-sum(cs))*z[0]
    rhs = m*order(C, 3)*ell+t*z[0]
    diff = (lhs-rhs)/(4*m)
    bound = (3*k-order(C, 3))*ell/4-float(q)*(ell+1/(2*log(4)))
    require(diff+1e-10 >= bound, "local obstruction")
    if k >= 8:
        require(bound > 0 and diff > 0, "wrong local sign for all tested coefficients")
    tally["three"] += 1


def check_match88(verbose=False, large=False):
    tally = Counter()
    for n in range(1, 1+(128 if large else 26)):
        a = weights(n)
        require(len(a) == 12 and min(a) >= 0 and gcd(*a) == 1, "primitive")
        require([sum(x**d for x in a) for d in (1, 2, 3)] ==
                [12*n, 14*n*n, 18*n**3], "three moments")
        tally["weights"] += 1
    rng = Random(880251)
    for _ in range(80 if large else 14):
        D = rng.choice((2, 3, 6, 10, 12, 15, 20, 30))
        def rows():
            return [(D, 0), (0, D), (rng.randrange(-9, 10), rng.randrange(-9, 10))]
        X, Y = rows(), rows()
        match(X, Y, D, tally, True)
        match(X+[(1+2j, 2-1j)], Y+[(2j, -1-1j)], D, tally, False)
    for k in range(1, 1+(80 if large else 12)):
        for q in (Fraction(3, 5), Fraction(2, 3), Fraction(1), Fraction(2)):
            for C in (1, 3**7):
                local_three(k, q, C, tally)
    a, b = weights(6), [6*j for j in weights(1)]
    x, y = enlarge(a, [(2,)])+enlarge(b, [(3,)]), enlarge(b, [(2,)])+enlarge(a, [(3,)])
    require(gram(x) == gram(y) and valuations(x, 2) > valuations(y, 2)
            and valuations(x, 3) < valuations(y, 3), "opposite local signs")
    tally["opposite"] += 1
    if verbose:
        print(dict(tally))
    return dict(id="NUM-MATCH-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 matched archimedean observations, independent integral "
                            "row checks and local obstruction on actual four-by-four inputs")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_match88(True, parser.parse_args().all_pairs))
