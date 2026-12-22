"""V88, exact tests of single-rate witnesses and unbounded-rate rounding."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, prod
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def read_word(b, c, k, n, rows):
    """Apply the prescribed local zero-one projection to one output tuple.

    In one shared-label block every output row selects a single column
    of the restricted input. The first n B positions come from the n
    mandatory factors. All other slots read a summand of the direct sum.
    """
    arity = len(rows)
    length = k*n
    value = 0
    for word in product((0, 1), repeat=length):
        if sum(word) < n:
            continue
        mandatory = [i for i in range(length) if word[i]][:n]
        optional = [i for i in range(length) if i not in mandatory]
        order = mandatory+optional
        require(sorted(order) == list(range(length)), "slot permutation")
        columns = [tuple(row[i] for i in order) for row in rows]
        choices = [1]*n+[word[i] for i in optional]
        require(len(optional) == (k-1)*n, "direct sum positions")
        value += prod((b if bit else c)[tuple(columns[s][i] for s in range(arity))]
                      for i, bit in enumerate(choices))
    return value


def check_word(arity, k, n, depth, rng, count):
    index = list(product((0, 1), repeat=arity))
    a = {x: rng.randint(-7, 7) for x in index}
    c = {x: (1 << depth)*rng.randint(-5, 5) for x in index}
    b = {x: a[x]-c[x] for x in index}
    for _ in range(count):
        rows = [tuple(rng.randrange(2) for _ in range(k*n)) for _ in range(arity)]
        terms = list(zip(*rows))
        # Independent coefficient computation in prod_i (C_i + z B_i).
        poly = [1]
        for x in terms:
            new = [0]*(len(poly)+1)
            for i, coeff in enumerate(poly):
                new[i] += c[x]*coeff
                new[i+1] += b[x]*coeff
            poly = new
        got = read_word(b, c, k, n, rows)
        require(got == sum(poly[n:]), "image differs from the retained word sum")
        exact = prod(a[x] for x in terms)
        require((got-exact) % (1 << (depth*((k-1)*n+1))) == 0,
                "discarded terms lost precision")


def check_round(a, denominator, t, n, copies, rem, rate, sign):
    """One-coordinate test with an odd denominator and large signed error."""
    size = copies*n + rem
    j = rate+2+abs(a).bit_length()
    b = 8*n*(rate+j+2)
    high = sign*(1 << b)*123456787
    core = a**n-high
    stopped = a**rem*sum(comb(copies, i)*core**(copies-i)*high**i
                         for i in range(copies//4+1))
    other = a**size-stopped
    mul = F((1 << (j*size)) // (denominator**size), 1 << (j*size))
    new_high = other*mul
    require(new_high.denominator == 1 and new_high.numerator % (1 << (rate*size)) == 0,
            "returning the high term after clearing denominators")
    base = t**size
    coefficient = mul * stopped / base
    precision = 1 << ((rate+3+abs(t).bit_length())*size)
    rounded = F(round(coefficient*precision), precision)
    error = F(a, denominator)**size - rounded*base - new_high
    require(abs(error)*(1 << (rate*size)) <= 1, "dyadic low error")


def sharp(n):
    count = sum(comb(2*n, j)*6**j for j in range(n))
    require(count <= 24**n and 48**n < 49**n, "strict rank comparison")
    if n <= 3:
        used = set()
        for letter in product(range(7), repeat=2*n):
            order = sum(x != 0 for x in letter)
            if order < n:
                col = (len(used), (1 << order)-1)
                require(col[0] < 24**n and col[1] < 2**n and col not in used,
                        "partial permutation")
                require((1 << col[1].bit_count()) == (1 << order), "diagonal weight")
                used.add(col)
        require(len(used) == count, "size by explicit enumeration")


def near_threshold(m):
    # alpha=1-2/m, rho=1-1/m.  Here g^r=(d+1)^r/2^(r/m).
    d = 2*m
    k = m*d.bit_length()+1
    r = 32*m*m
    den = 1 << (r//m)
    length = ((d+1)**r + den - 1)//den
    require((r+1)*length < d**r, "rank at near-critical factor")
    # log2 norm_1(X) <= k+log2 d <= k+d.bit_length()
    require((m-2)*r*(k+d.bit_length())+m < k*r*(m-1), "precision slack")
    require((d+1)**m < 2*d**m, "generating function base")


def check_precision88(verbose=False, full=False):
    rng = Random(88023)
    counts = Counter()
    for arity in ((2, 3, 5) if full else (2, 3)):
        for k, n in (((2, 1), (2, 2), (3, 2), (4, 2), (3, 3)) if full else ((2, 1), (3, 2))):
            for depth in ((1, 3, 7, 15) if full else (2,)):
                count = 10 if full else 4
                check_word(arity, k, n, depth, rng, count)
                counts["maps"] += count
    for n in range(1, 5 if full else 3):
        for copies in (1, 3, 4, 7, 9) if full else (2, 4):
            for r in range(n):
                for a, d, t in ((2, 3, 5), (11, 5, -2), (-4, 15, 3)):
                    for rate in ((1, 3, 9) if full else (2,)):
                        for sign in (-1, 1):
                            check_round(a, d, t, n, copies, r, rate, sign)
                            counts["rounding"] += 1
    for n in range(1, 121 if full else 5):
        sharp(n)
        counts["rank"] += 1
    for m in ((3, 4, 8, 10, 15, 20, 32, 50, 64, 100) if full else (3, 10)):
        near_threshold(m)
        counts["fraction"] += 1
    if verbose:
        print(counts)
    return dict(id="NUM-PRECISION-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 integer one-rate restrictions, dyadic return from cleared "
                            "targets and primitive diagonal rank obstruction")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_precision88(True, parser.parse_args().all_pairs))
