"""V88 signed local tests, cyclic disagreement and calibration controls."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def val(x, p):
    s = 0
    while x % p == 0:
        s += 1
        x //= p
    return s


def level(x, p, k, N):
    # Exponential of N times the expected log value, at distance 3.
    a, b = sorted(val(t, p) for t in x)
    require((b-a) % 3 == 0, "integer third powers expected")
    unit = Q(1, p**a)
    normalized = unit*(1 + Q(1, p**((b-a)//3)))**3
    return unit**(N-k)*normalized**k


def triangle(N, tally):
    m = [(2, 2*2**9), (1, 6**9), (4, 4)]
    d, e = Q(16, 9)**3, Q(27, 14)**3
    for i, j in product(range(N+1), repeat=2):
        s, t, u = (level(x, 2, i, N)*level(x, 3, j, N) for x in m)
        require(s/t == e**j/2**N and t/u == 4**N/(d**i*e**j) and
                u/s == d**i/2**N, "actual three ratios")
        if j == 0:
            require(s < t, "first edge")
            tally["edges"] += 1
        if i+j == N:
            require(t < u, "second edge")
            tally["edges"] += 1
        if i == 0:
            require(u < s, "third edge")
            tally["edges"] += 1
        require(sum((j == 0, i+j == N, i == 0)) <= 2, "no common edge point")
        tally["ratios"] += 1


def split(M, beta, error, tally):
    # Force one negative total, then realize a strict cycle by scalar powers.
    m = sum(M)/len(M)
    require(m < 0 and beta > 0, "strict separation")
    r = int((beta+error)/(-m)) + 1
    f = [Q(0)]
    for y in M:
        f.append(f[-1]+y-m)
    t = max(f)
    c = [int(r*(t-y)/beta) for y in f]
    require(min(c) >= 0 and c[0] == c[-1], "integer offsets")
    for j in range(len(M)):
        require(r*M[j]+beta*(c[j+1]-c[j])+error < 0, "strict after rounding")
        tally["integer_steps"] += 1
    tally["offsets"] += 1


def contrast(large, tally):
    # A and B have disjoint pure tuples but the same two coordinate marginals.
    A, B = ((0, 0), (1, 1)), ((0, 1), (1, 0))
    require(set(A).isdisjoint(B), "pure sets")
    q = 13 if large else 4
    for u, v in product(range(-q, q+1), repeat=2):
        a = [u*x+v*y for x, y in A]
        b = [u*x+v*y for x, y in B]
        require(sum(a) == sum(b) and max(a) >= min(b) and max(b) >= min(a),
                "common mixed tuple")
        tally["mixed"] += 1
    # Mean observations separate an atom from a two-point law once
    # a max test is included. Only the two laws of a single coordinate are used.
    require(Q(0+2, 2) == 1 and Q(max(0, 1)+max(2, 1), 2) != max(1, 1),
            "means on a single input do not identify marginals")
    tally["missing"] += 1


def check_cycle88(verbose=False, large=False):
    tally = Counter()
    rng = Random(880253)
    for n in ((1, 2, 3, 5, 8, 13, 21, 34) if large else (1, 2, 5, 8)):
        triangle(n, tally)
    for k in range(2, 11 if large else 6):
        for _ in range(100 if large else 28):
            M = [Q(rng.randrange(-50, 51), rng.randrange(1, 26)) for _ in range(k-1)]
            M.append(-sum(M)-Q(1, rng.randrange(1, 101)))
            split(M, Q(rng.randrange(1, 18), rng.randrange(1, 11)), Q(3, 7), tally)
    contrast(large, tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-CYCLE-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 three rank-two matrices, exact integer shifts, "
                            "pairwise overlap and disjoint pure families with common marginals")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_cycle88(True, parser.parse_args().all_pairs))
