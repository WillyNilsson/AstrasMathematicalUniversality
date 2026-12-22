"""V88, exact cross-checks for the height interval and two-count tree."""
from collections import Counter
from itertools import product
from math import prod
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def combine(p, q):
    out = Counter()
    for (a, b), x in p.items():
        for (c, d), y in q.items():
            out[a+c, b+d] += x*y
    return out


def direct(letters):
    out = Counter()
    for w in product(range(3), repeat=len(letters)):
        out[w.count(0), w.count(2)] += prod(a[i] for a, i in zip(letters, w, strict=True))
    return out


def tree(letters, ell):
    layer = [direct(letters[j:j+ell]) for j in range(0, len(letters), ell)]
    while len(layer) > 1:
        layer = [combine(layer[j], layer[j+1]) for j in range(0, len(layer), 2)]
    return layer[0]


def paths(rng, ell, turns, tally):
    # Evaluate before contraction at one assignment of all ports.
    # Letters have common denominator five and the third is even.
    # Compare every count pair, including empty and cancelled groups.
    n = 4*ell
    for _ in range(turns):
        v = [rng.randrange(2) for _ in range(n)]
        letters = []
        for x in v:
            e, g = rng.randrange(-4, 5), 10*rng.randrange(-3, 4)
            letters.append((5*x-e-g, e, g))
        a = tree(letters, ell)
        b = direct(letters)
        require(dict(a) == dict(b), "all count pairs")
        require(sum(a.values()) == 5**n*prod(v), "signed total")
        for j in range(1, n+1):
            high = sum(x for (r, s), x in a.items() if s >= j)
            require(high % (5**n*2**j) == 0, "integral after grouping")
            if any(x % 5**n for (r, s), x in a.items() if s >= j):
                tally["fractional groups"] += 1
            for i in range(n+1):
                kept = sum(x for (r, s), x in a.items() if s < j and r >= i)
                few = sum(x for (r, s), x in b.items() if s < j and r < i)
                require(few+high+kept == 5**n*prod(v), "two complementary cuts")
                tally["partitions"] += 1
        tally["trees"] += 1


def schedule(t, A, u, H, J, tally):
    # Use integer logarithmic parameters and K >= J + 4H/u^2.
    K = J+(4*H+u*u-1)//(u*u)
    require(2*K*u*t <= A <= t*t, "window")
    B = (K*t*t+A-1)//A
    m = 1 << ((t//(B*u)).bit_length()-1)
    ell = (t+m*u-1)//(m*u)
    N = m*m*ell
    require(J <= B <= ell <= 2*B and m*ell*u >= t, "coverage")
    require(J*m*ell*u <= (J+1)*t, "projection")
    require(A <= 4*K*u*u*N and H*N <= A, "height")
    tally["budgets"] += 1


def check_quadgrid88(verbose=False, large=False):
    tally = Counter()
    rng = Random(880075)
    paths(rng, 1, 150 if large else 24, tally)
    paths(rng, 2, 45 if large else 3, tally)
    for k in range(101 if large else 20):
        fee = lambda h: 4*2**((h+1)//2)*(h+1)
        computed = fee(2*k)+sum(2**(2*k-h)*fee(h) for h in range(1, 2*k+1))
        require(computed == 52*4**k-(16*k+48)*2**k, "cost per cell")
        tally["costs"] += 1
    for _ in range(4000 if large else 125):
        u, H, J = (rng.randrange(1, 100) for _ in range(3))
        K = J+(4*H+u*u-1)//(u*u)
        C = 2*K*u
        t = C+rng.randrange(10**rng.randrange(0, 60))
        for A in (C*t, t*t, rng.randint(C*t, t*t)):
            schedule(t, A, u, H, J, tally)
    require(tally["fractional groups"] > 0, tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-QUAD-GRID-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 binary count convolution versus full expansion, exact "
                            "high-error cancellation, tree charges and scale bounds")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_quadgrid88(True, parser.parse_args().large))
