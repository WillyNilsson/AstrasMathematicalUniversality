"""V88, exact testing of the two-axis estimates and finite congruence data.

No numerical values for a general geometry are assumed. The independent
matrix control uses Smith exponents and ordinary binomial counts.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, isqrt
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def obstruction(a, b, eps):
    """A strict contraction by 1-eps forces a strict shifted cut inequality."""
    t, u = (abs(x-y) for x, y in zip(a, b))
    if not t or not u:
        return False
    s = t*t+u*u
    r = max(sum(map(abs, a)), sum(map(abs, b)), t+u)
    R = r+1+int(4*(t+u)*r*r/(eps*s))
    error = F((t+u)*r*r, R-r)
    # Check each signed terminal bound by squaring, without taking a root.
    a1 = tuple(x if x > y else -x for x, y in zip(a, b))
    b1 = tuple(y if x > y else -y for x, y in zip(a, b))
    a2, b2 = (F(t, 2), F(-u, 2)), (F(-t, 2), F(u, 2))
    bounds = []
    for c, d, orientation in ((a1, b1, 1), (a2, b2, -1)):
        estimate = 0
        for i, factor, sign in ((0, t, 1), (1, u, orientation)):
            for x, k in ((c, sign), (d, -sign)):
                sq = (R-k*x[i])**2+x[1-i]**2
                upper = R-k*x[i]+F(r*r, 2*(R-r))
                require(upper > 0 and sq <= upper**2, "terminal projection")
                estimate += factor*upper
        require(estimate == 2*R*(t+u)-s+error, "direction or reversed wire")
        bounds.append(2*R*(t+u)-estimate)
    add = [(1+eps)*(1-eps)**2*s**2, (1-eps)*s**2]
    for gap, cost_sq in zip(bounds, add):
        require(gap > 0 and cost_sq < gap**2, "a shifted cut failed to be strict")
    # Negative control. With the shift deleted the second bound cannot certify.
    require(bounds[1]**2 < s**2, "unshifted cutoff")
    return True


def connectors(n, j, k):
    bits = j*n
    left = 2*bits*(k-n)
    extra = 2*k*(k-bits)
    require(min(left, extra) >= 0 and 2*(left+extra) == 4*(k*k-j*n*n),
            "cost of enlarging the two labels")
    if k <= 6:
        # Join the end connectors and the parallel new wire, summing over
        # all inner letters. The resulting maximum entry norm stays one.
        for x, y in product(range(2**k), repeat=2):
            a, b = divmod(x, 2**bits)
            c, d = divmod(y, 2**bits)
            entry = sum(int(a == c and b == i and d == i) for i in range(2**bits))
            require(entry == (x == y), "wire contraction")


def diagonal_tail(m):
    """Smith exponents at 2 or 3 for tensor powers of diag(2,3).

    To approximate modulo p^j one has to keep all directions of order < j.
    Here the allowable rank fraction is 2^(-ceil(m^(3/4))).  The control
    checks the exact tail cutoff in a fixed width, without extra wires.
    """
    g = isqrt(isqrt(m**3))
    g += int(g**4 < m**3)
    budget = 1 << (m-g)
    kept = 0
    j = 0
    while kept + comb(m, j) <= budget:
        kept += comb(m, j)
        j += 1
    require(kept <= budget < kept+comb(m, j), "Smith rank cutoff")
    require(0 < j <= (m+1)//2, "Smith exponent median")
    if m <= 11:
        vals = [sum(word) for word in product((0, 1), repeat=m)]
        require(sum(x < j for x in vals) == kept, "Smith words at 2")
        require(sum(m-x < j for x in vals) == kept, "Smith words at 3")
    return F(j, m)


def clear_prime(a, d, p, depth):
    modulus = p**depth
    # Rational version of clearing by a multiplier congruent to one.
    mul = d*pow(d, -1, modulus)
    z = F(a, d)
    require((mul*z).denominator == 1 and 0 < mul < modulus*d, "CRT size")
    require(((mul*z-z).numerator % modulus) == 0, "CRT precision")


def check_axes88(verbose=False, full=False):
    rng = Random(88021)
    n = 15 if full else 5
    counts = Counter()
    for _ in range(1400 if full else 90):
        x = tuple(rng.randint(-n, n) for _ in range(4))
        for eps in (F(1, 2), F(1, 17), F(1, 100000)):
            counts["shifted"] += int(obstruction(x[:2], x[2:], eps))
    for r, j in product(range(1, n+1), repeat=2):
        for k in sorted({r*j, r*j+1, 2*r*j, 3*r*j+1}):
            connectors(r, j, k)
            counts["connectors"] += 1
    for p, d, depth in product((2, 3, 5, 7), range(1, n+1), range(1, n+1)):
        if d % p:
            clear_prime(rng.randint(-200, 200), d, p, depth)
            counts["division"] += 1
    for m in list(range(1, 40 if full else 13))+[81, 256, 625, 1024]:
        diagonal_tail(m)
        counts["two_primes"] += 1
    if verbose:
        print(counts)
    return dict(id="NUM-AXES-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 rational shifted crossing bounds, two-wire extensions, "
                            "CRT clearing and two-prime matrix ranks")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_axes88(True, parser.parse_args().all_pairs))
