"""V88, exact quadratic-ring controls for the ordinary and ideal tests."""

from collections import Counter
from math import isqrt
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def sub(x, y):
    return x[0]-y[0], x[1]-y[1]


def mul(x, y, d=2):
    a, b = x
    c, e = y
    return a*c+d*b*e, a*e+b*c


def conj(x):
    return x[0], -x[1]


def norm(x, d):
    return x[0]**2-d*x[1]**2


def power(x, exponent, d=2):
    r = 1, 0
    for _ in range(exponent):
        r = mul(r, x, d)
    return r


def div(x, k):
    require(all(t % k == 0 for t in x), "nonintegral quotient")
    return tuple(t//k for t in x)


def multiple(x, y, d):
    return all(t % abs(norm(y, d)) == 0 for t in mul(x, conj(y), d))


def real_quadratic(m, t):
    """Simultaneous gluing at the two primes over 7, above 2, and at infinity.

    Scalar tests of integrality and separate embedding bounds only.
    All field operations use the basis 1, sqrt(2).
    """
    a, b = 2**m, 7**m
    r = 3
    for j in range(1, m):
        lifts = [r+h*7**j for h in range(7) if ((r+h*7**j)**2-2) % 7**(j+1) == 0]
        require(len(lifts) == 1, "unique lift")
        r = lifts[0]
    require((r*r-2) % b == 0, "root modulo 7^m")
    # Match the two roots modulo 7^m and vanish modulo 2^m.
    scale = a*pow(a*2*r, -1, b)
    lp, lm = (r*scale, scale), (r*scale, -scale)
    l2 = 1-2*r*scale, 0
    selectors = (lp, lm, l2)
    primes = (power((3, -1), m), power((3, 1), m), (a, 0))
    require(norm(primes[0], 2) == b and norm(primes[1], 2) == b, "split norm")
    for i, l in enumerate(selectors):
        for j, p in enumerate(primes):
            require(multiple(sub(l, (int(i == j), 0)), p, 2), "CRT selector")
    zf = (0, 0)
    for i, (l, p) in enumerate(zip(selectors, primes)):
        z = sub(t, mul(p, (i+1, 2-i)))
        zf = sub(zf, mul((-l[0], -l[1]), z))
    y = div(sub(t, zf), a*b)
    require(sub(t, mul((a*b, 0), y)) == zf, "cleared subtraction")

    den = 1 << (20*m)
    # Embed (1/2, +/-1/(2 sqrt(2))) to within one basis unit / den.
    dp = den//2, isqrt(den*den//8)
    dm = conj(dp)
    ep = power((-1, 1), 5*m)
    em = conj(ep)
    zp, zm = sub(t, ep), sub(t, em)
    zi = sub(mul(dp, zp), mul((-dm[0], -dm[1]), zm))
    dnum = sub(zi, mul((den, 0), zf))
    err = sub(mul((a*b*den, 0), y), dnum)
    require(err == sub(mul((den, 0), t), zi), "cleared numerator")
    require((abs(err[0])+2*abs(err[1]))*2**m < den*a*b, "both errors small")
    # Interchanging the embedding selectors leaves an error >1.
    bad = sub(mul(dm, ep), mul((-dp[0], -dp[1]), em))
    require(abs(bad[0]) > den*a*b and bad[1] == 0, "wrong embedding control")


def ideal(family, k, rng):
    """Lift, round to a denominator, and test membership and sizes."""
    if family == "nonprincipal":
        # In Z[sqrt(-5)], P=(2,1+sqrt(-5)) has index two and P^2=(2).
        # I=2^k P.  No generator of I could have norm two after dividing by 2^k.
        d, q, size = -5, (2**(k+1), 0), 2**(2*k+1)

        def in_ideal(z):
            return all(c % 2**k == 0 for c in z) and sum(z) % 2**(k+1) == 0
    else:
        d = -1
        gen = {"split": (2, 1), "conjugate": (2, -1),
               "inert": (3, 0), "ramified": (1, 1)}[family]
        q = power(gen, k, d)
        size = norm(gen, d)**k

        def in_ideal(z):
            return multiple(z, q, d)

    require(in_ideal(q) and size <= norm(q, d) <= 2*size, "small ideal element")
    h = rng.randint(200, 500)
    g = tuple(h*((2*z+h)//(2*h)) for z in q)
    require(all(2*abs(z) <= h for z in sub(g, q)), "nearest multiple")
    gt = div(g, h)
    upper_x, upper_b = 0, 0
    for _ in range(6):
        y = rng.randrange(1, 5), rng.randrange(-3, 4)
        e = rng.choice((-1, 1)), 0
        # D = y-e/h, X = Qy-MD, B = -MD.
        num = sub(mul((h, 0), y, d), e)
        b = mul((-gt[0], -gt[1]), num, d)
        x = sub(mul(q, y, d), (-b[0], -b[1]))
        require(in_ideal(sub(x, b)), "ideal congruence")
        alt = mul(sub(q, g), y, d)
        require(sub(x, alt) == mul(gt, e, d), "rounding error")
        upper_x += isqrt(norm(x, d))+1
        upper_b += isqrt(norm(b, d))+1
    # Bounds are for the whole absolute sum, hence also for the Frobenius norm.
    require(16*upper_x**2 <= size and upper_b**2 <= 128**2*size, "embedding sizes")


def perimeter(n, modulus):
    # Small integer pair at depth n, one row on the perimeter, eight active entries.
    q = 2**n
    u = [3, -2, 4, -1, 0, 1, 2, -1]
    y = [(-2)**i for i in range(len(u))]
    v = [a-q*b for a, b in zip(u, y)]
    l = ((modulus+q//2)//q)*q
    b = [z*(l//q) for z in v]
    x = [modulus*z+w for z, w in zip(y, b)]
    require(4*sum(map(abs, u)) <= q, "tiny original absolute error")
    require(all((z-w) % modulus == 0 for z, w in zip(x, b)), "arbitrary modulus")
    require(all(q*z == modulus*a+(l-modulus)*w for z, a, w in zip(x, u, v)),
            "recombination after rounding")
    require(0 < 4*sum(map(abs, x)) <= modulus, "small test")
    require(sum(map(abs, b)) <= modulus*2**(4*n), "large test")


def bad_weight(n):
    # S=(2+i)I_2 vs scalar, rank two vs one. Wrong weight log 5 gives rate one.
    q = 2, 1
    field_norm = norm(q, -1)
    frobenius_sq, absolute_sq = 2*field_norm, 4*field_norm
    require(field_norm < frobenius_sq <= absolute_sq < field_norm**2,
            "norm squares and wrong precision")
    a = power(q, n, -1)
    require(multiple(a, power(q, n, -1), -1), "zero passes wrong precision")
    require(not multiple(a, power(q, 2*n, -1), -1), "zero fails correct precision")
    require(norm(a, -1) == 5**n and 2**n > 1, "rank and norm")


def check_window88(verbose=False, full=False):
    rng = Random(88024)
    counts = Counter()
    for m in (range(1, 26) if full else (1, 6)):
        for _ in range(10 if full else 2):
            real_quadratic(m, (rng.randint(-5, 5), rng.randint(-7, 7)))
            counts["real"] += 1
    for k in (range(40, 61) if full else (40, 47)):
        for family in ("split", "conjugate", "inert", "ramified", "nonprincipal"):
            for _ in range(10 if full else 1):
                ideal(family, k, rng)
                counts[family] += 1
    for n in (range(8, 41) if full else (8, 17)):
        p = 2**(4*n)
        for modulus in (p, p+1, p+2**(n-1), 3*p-7, 5**(5*n), p**5+37):
            perimeter(n, modulus)
            counts["modulus"] += 1
    for n in (range(1, 121) if full else (1, 4)):
        bad_weight(n)
        counts["weight"] += 1
    if verbose:
        print(counts)
    return dict(id="NUM-WINDOW-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 quadratic ideal rounding, simultaneous embeddings, "
                            "arbitrary perimeter moduli and split-prime weight control")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_window88(True, parser.parse_args().all_pairs))
