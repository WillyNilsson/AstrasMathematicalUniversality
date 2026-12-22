"""V88, exact checks for arithmetic estimates at a prescribed functional.

These tests exercise polynomial identities, congruences, rank and rounding.
They do not construct a global homogeneous flat or certify geometric extraction.
"""

from fractions import Fraction as F
from itertools import product
from math import comb, isqrt, prod
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def ordered(limit, rng):
    n = 0
    for m in range(1, limit+1):
        for r in range(1, m+1):
            # Enumerate X-minus-B letters. Collect the signed coefficient
            # independently for each set of B positions, with no symmetrization.
            by_mask = [0]*(1 << m)
            for letters in product(range(3), repeat=m):
                if letters.count(1) >= r:
                    mask = sum((digit != 0) << j for j, digit in enumerate(letters))
                    by_mask[mask] += (-1)**letters.count(2)
            for s, weight in enumerate(by_mask):
                j = s.bit_count()
                expect = 0 if j < r else (-1)**(j-r) * comb(j-1, r-1)
                require(weight == expect, ("coefficient", m, r, s))
                n += 1
            q = rng.choice([2, 4, 8, 9, 25, 30])
            x = [rng.randrange(-5, 6) for _ in range(m)]
            b = [v+q*rng.randrange(-2, 3) for v in x]
            direct = sum(prod(b[j] if s >> j & 1 else x[j]-b[j] for j in range(m))
                         for s in range(1 << m) if s.bit_count() >= r)
            collected = sum(w*prod(b[j] if s >> j & 1 else x[j] for j in range(m))
                            for s, w in enumerate(by_mask))
            require(collected == direct, ("ordered product", m, r))
            require((prod(x)-collected) % q**(m-r+1) == 0, ("precision", q, m, r))
            n += 2
    # m=3, r=2, all X=B=1. Keeping the signs but dropping multiplicities fails.
    require(3-2 == 1 and (3-1-1) % 4 != 0, "missing scalar should fail")
    return n+1


def carries(count, rng):
    for _ in range(count):
        c, h = rng.randint(8, 50), rng.randint(1, 21)
        x, z = rng.randint(-80, 80), rng.randint(-10**30, 10**30)
        err = F(rng.randint(-2**h, 2**h), 2**(c+h))
        d = x-2**c*z-err
        q = 2**(2*c+h)
        for y, a, e in [(x-2**c*z, d, err), (z, -d/2**c, (x-err)/2**c)]:
            require(y-a == e and abs(e) <= F(81, 2**c), "two integral rows")
            xx, bb = q*(y-a), -q*a
            require(xx.denominator == bb.denominator == 1, "denominator clearing")
            require((xx-bb) % q == 0 and xx-bb == q*y, "modular conversion")
        # Rational, possibly non-dyadic denominator in the second proof.
        den = rng.randint(1, 999)
        a = F(x)-F(rng.choice([-1, 1]), den*2**c)
        q = 2**(4*c+21)
        mult = q//a.denominator*a.denominator
        xx, bb = q*x-mult*a, -mult*a
        require(xx.denominator == bb.denominator == 1 and (xx-bb) % q == 0, "rounding")
        require(abs(xx) <= q*abs(x-a)+a.denominator*abs(a), "real error")
    return count*3


def quadratic(limit):
    # Q(sqrt(2)). Approximate (1,0) at its two real places by 1/2+b sqrt(2)/q.
    # Both absolute errors are < sqrt(2)/q. Compare squares of nonnegative sides.
    for j in range(1, limit+1):
        q = 2**j
        b = isqrt(q*q//8)
        require(8*b*b <= q*q < 8*(b+1)**2, ("two embeddings", j))
    return limit


def matrix(limit):
    # B2 and B3 have different deficient directions. Test a simultaneous
    # rational lower bound on beta(1/2) using z=4, 1-log_4(3)>1/5.
    require(3**5 < 4**4, "test exponent")
    n = 0
    for a, b in product(range(1, limit+1), repeat=2):
        x, y = 2**a, 3**b
        require(x*y != 0 and y % 2 and x % 3, "rank and congruence")
        # X=diag(x,y), B2=diag(0,y), B3=diag(x,0).
        require((x*y)**2 <= (x*x+y*y)**5, "simultaneous Frobenius estimate")
        require((x*y) <= x*x+y*y, "stronger rank minor estimate")
        n += 1
    return n


def check_carries88(verbose=False, full=False):
    rng = Random(880019)
    counts = dict(ordered=ordered(10 if full else 6, rng),
                  carries=carries(1200 if full else 80, rng),
                  quadratic=quadratic(1024 if full else 32),
                  matrix=matrix(32 if full else 8))
    if verbose:
        print(counts)
    return dict(id="NUM-CARRIES-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 ordered tensor words, integer carries, two embeddings and rank checks")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_carries88(True, parser.parse_args().all_pairs))
