"""V88, exact controls for the common-row and sign-equation proof."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import factorial, lcm
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def alternatives(patterns, m):
    """Eliminate rows, retaining combinations for a failing equation."""
    pivots = []
    for i, pattern in enumerate(patterns):
        v = list(map(Fraction, pattern))
        w = [Fraction(j == i) for j in range(len(patterns))]
        for k, row, comb in pivots:
            t = v[k]
            v = [a - t*b for a, b in zip(v, row)]
            w = [a - t*b for a, b in zip(w, comb)]
        if any(v):
            k = next(j for j, a in enumerate(v) if a)
            pivots.append((k, [a/v[k] for a in v], [a/v[k] for a in w]))
        elif sum(w):
            den = lcm(*(a.denominator for a in w))
            z = [int(a*den) for a in w]
            require(0 < abs(sum(z)) <= sum(map(abs, z)) <= factorial(m+1)
                    and sum(bool(a) for a in z) <= m+1, z)
            require(all(sum(a*r[k] for a, r in zip(z, patterns)) == 0
                        for k in range(m)), (patterns, z))
            return None, z
    c = [Fraction(0)]*m
    for k, row, comb in reversed(pivots):
        c[k] = sum(comb) - sum(a*b for a, b in zip(row, c))
    require(max(map(abs, c)) <= factorial(m) and
            all(sum(a*b for a, b in zip(row, c)) == 1 for row in patterns), c)
    return c, None


def subs(xs):
    return (t for size in range(len(xs)+1) for t in combinations(xs, size))


def balls(rows, size):
    # Rows may repeat. Build all signed walks of length at most size.
    g = {(0, 0)}
    for _ in range(size):
        g |= {(a+j, b+j*x) for x in rows for a, b in g for j in (-1, 1)}
    return g


def packing(rows, size, tally):
    full = balls(rows, 2*size)
    # Choose indices instead of values to preserve multiplicities.
    for ix in subs(range(len(rows))):
        if 3*len(ix) < len(rows):
            continue
        t = [rows[i] for i in ix]
        small, big = balls(t, size), balls(t, 2*size)
        for x in rows:
            if any((j, j*x) in big for j in range(1, 2*size+1)):
                tally['represented'] += 1
                continue
            union = {(a+j, b+j*x) for a, b in small for j in range(size)}
            require(len(union) == size*len(small) and union <= full,
                    (x, t, size, len(union)))
            tally['packing'] += 1


def denominators(rng, m, tally):
    # Arbitrary nonzero integer numerators, common denominator computed
    # directly by Fraction. Test tiny and huge signed carries, including zero.
    c, r = factorial(m+1), rng.randrange(2, 20)
    j = [rng.randint(1, r) for _ in range(m+1)]
    z = [rng.randint(-30, 30) for _ in j]
    q = sum(Fraction(a, b) for a, b in zip(z, j))
    M = 2*c*r**(m+1)
    d = rng.choice((-1, 1))*rng.randint(1, c)
    for u in (q, Fraction(0), Fraction(1, r**(m+1))):
        require(u.denominator <= r**(m+1) and abs(d - M*u) > Fraction(1, 2),
                (d, M, u))
        tally['gap'] += 1


def check_short88(verbose=False, large=False):
    tally = Counter()
    rng = Random(880263)
    for xs in ((0, 1, 1, 5, 6, 9, 12), (-7, -7, 0, 17, 18), (1, 1, 1)):
        for size in range(2, 8 if large else 4):
            packing(xs, size, tally)
    for m in range(1, 4):
        for patterns in subs(list(product((-1, 1), repeat=m))):
            c, _ = alternatives(patterns, m)
            tally['inconsistent' if c is None else 'solvable'] += 1
    for m in range(4, 11 if large else 7):
        words = list(product((-1, 1), repeat=m))
        for _ in range(300 if large else 30):
            c, _ = alternatives(rng.sample(words, rng.randrange(1, m+4)), m)
            tally['inconsistent' if c is None else 'solvable'] += 1
            denominators(rng, m, tally)
    for s, K in product(range(2, 81 if large else 15), (1, 2, 7, 101)):
        # Round log s up and check the integer inequalities at the next n.
        n = 128*(K+1)*s**3*(1+(s-1).bit_length())+1
        L, b, C = 32*(K+1)*s*s, n//(2*s), factorial(s)
        d = (1 << s)*(C+1)
        require(2*L <= b and 2*s*(4*K*n+b+2) < L*b and
                2*L*(d-1).bit_length() < n and
                n > 2*(4*C*C).bit_length() and
                b*s+(2*C-1).bit_length() <= n, (s, K))
        tally['exponents'] += 1
    require(all(tally[k] for k in ('packing', 'represented', 'solvable',
                                    'inconsistent', 'gap', 'exponents')), tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-SHORT-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 integer short sums, bounded sign solutions, "
                            "inconsistent subsystems, and two-error gaps")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_short88(True, parser.parse_args().large))
