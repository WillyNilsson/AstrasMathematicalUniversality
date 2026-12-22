"""V88 signed masks, squared mass, postcomposition and limits. Exact small tests."""

from fractions import Fraction as Q
from itertools import product
from math import prod
from random import Random

if __package__:
    from .line87 import multiply, require, transpose
else:
    from line87 import multiply, require, transpose


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def sq(x):
    return sum(i*i for i in x)


def split(row, tests, rng):
    """Integer checks with a slightly smaller threshold than 4 log(8m)."""
    length = ((len(row)-1).bit_length()+1)//2
    bound = 276*((8*len(tests)).bit_length()-1)
    constraints = [(x, bound*sq(x)) for x in tests]
    rest, terms = list(row), []
    for _ in range(length):
        for _try in range(128):
            signed = [rng.choice((-1, 1))*i for i in rest]
            if all(100*dot(signed, x)**2 <= b for x, b in constraints):
                break
        else:
            raise AssertionError("no balanced mask found within deterministic trial budget")
        terms.append(signed)
        rest = [(a-b)//2 for a, b in zip(rest, signed, strict=True)]
        require(all(v in (0, 1) for v in rest), "residual mask")
    terms.append(rest)
    require([sum((2**index)*v for index, v in enumerate(col)) for col in transpose(terms)]
            == list(row), "digit reconstruction")
    # Stress-test the residual against the same cutoff on these samples.
    # The proof allows the larger cutoff (1+a) for the residual.
    require(all(100*dot(term, x)**2 <= b for term in terms for x, b in constraints),
            "signed or residual row bound")
    return terms, Q(bound, 100)


def masks(extended):
    rng = Random(8812)
    count = 0
    for d in (1, 2, 5, 23, 64, 256):
        ones = [1]*d
        for _ in range(24 if extended else 3):
            tests = [ones, [0]*d] + [[rng.randrange(-5, 6) for i in range(d)]
                                      for _ in range(9 if extended else 2)]
            for row in (ones, [rng.randrange(2) for _ in range(d)], [0]*d):
                terms, bound = split(row, tests, rng)
                require(len(terms) == ((d-1).bit_length()+1)//2+1, "digit count")
                for x in tests:
                    require(sum(2**j*dot(m, x) for j, m in enumerate(terms)) == dot(row, x),
                            "signed contraction")
                    count += 1
                if row == ones and d == 256:
                    require(dot(row, ones)**2 > bound*sq(ones), "naive recombination is too large")
                    count += 1
    return count


def two_axes(extended):
    rng = Random(8813)
    count = 0
    for d, e in ((2, 1), (6, 9), (24, 17)):
        for t in range(12 if extended else 2):
            T = [[rng.randrange(-3, 4) if t else 1 for _ in range(e)] for _ in range(d)]
            left = [[rng.randrange(2) for _ in range(d)] for _ in range(4)]
            right = [[rng.randrange(2) for _ in range(e)] for _ in range(3)]
            true = multiply(multiply(left, T), transpose(right))
            squared = sum(map(sq, T))
            lterms = []
            for row in left:
                terms, a = split(row, transpose(T), rng)
                lterms.append(terms)
            parts = [multiply(M, T) for M in transpose(lterms)]
            # Every prior digit and row goes into the next simultaneous test.
            tests = [x for M in parts for x in M]
            rterms = []
            for row in right:
                terms, b = split(row, tests, rng)
                rterms.append(terms)
            output = [[0]*len(right) for _ in left]
            for i, U in enumerate(parts):
                for j, V in enumerate(transpose(rterms)):
                    image = multiply(U, transpose(V))
                    for s in range(len(left)):
                        for t2 in range(len(right)):
                            value = image[s][t2]
                            require(value*value <= a*b*squared, "iterated Euclidean bound")
                            output[s][t2] += 2**(i+j)*value
                            count += 1
            require(output == true, "recombine signed and residual images")
            count += 1
    return count


def energy(entries):
    groups = {}
    for key, x in entries:
        groups[key] = groups.get(key, 0)+x
    return sq(groups.values())


def masses(extended):
    count = 0
    for n in range(2, 7 if extended else 5):
        for values in product(range(-1, 2), repeat=n):
            for d, e in product(range(1, 4), repeat=2):
                entries = [((s % d, (s//2) % e), x) for s, x in enumerate(values)]
                E = energy(entries)
                merged = [(i+3*j, x) for (i, j), x in entries]
                require(E == energy(merged), "merge is not erasure")
                require(sum(energy((key, x) for key, x in entries if key[0] == k)
                            for k in range(d)) == E, "fibre sum")
                require(energy(((u, v), a*b) for u, a in entries for v, b in entries)
                        == E**2, "integral tensor product")
                count += 3
    require(energy([(0, 1), (0, 1)]) == 4 and energy([(0, 1), (0, -1)]) == 0,
            "repeated sample controls")
    return count + 1


def postcompose(extended):
    count = 0
    for d in range(1, 6 if extended else 4):
        for row in product((0, 1), repeat=d):
            for column in product((0, 1), repeat=d):
                coefficient = dot(row, column)
                require(sum(2**b*((coefficient >> b) & 1) for b in range(d.bit_length()))
                        == coefficient, "binary postcomposition")
                count += 1
        # The form on this output has mass 1. Its pullback has mass d.
        ones = [1]*d
        require(sum(abs(i) for i in ones) == d, "mass loss cannot just be omitted")
        count += 1
    for t in (1, 8, 10**20+37):
        for words in (1, 3, 19, 10**10+7):
            for c in (0, 3, 10**12):
                # In base two with log dimension 5 and test slope 7.
                error = Q(7*(c+5*t), words*t)
                require(error == Q(35, words)+Q(7*c, words*t), "root cost grows with power")
                count += 1
    return count


def check_digits88(verbose=False, extended=False):
    counts = {f.__name__: f(extended) for f in (masks, two_axes, masses, postcompose)}
    if verbose:
        print(counts)
    return dict(id="NUM-DIGITS-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 signed binary masks, residual recovery, aggregate energy and output costs")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_digits88(True, parser.parse_args().all_pairs))
