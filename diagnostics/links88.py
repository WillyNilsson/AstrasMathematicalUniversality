"""V88, the cost of pairwise links and the limit of counting their supports.

All denominators, ranks and entropy decisions are exact. A floating estimate
only initializes a loop whose integer inequalities determine each root.
"""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import prod
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


# As in seam87.upper_bound, use the two slopes in links.md.
def upper_bound(p, q):
    """Cover the sorted probability triangle with certified tangent bounds."""
    scale = 10**11

    @lru_cache(maxsize=None)
    def power(k, den, a, b):
        # Return ceil(scale * (k/den) ** (a/b)).
        t = int(scale * (k/den)**(a/b))
        target, factor = k**a * scale**b, den**a
        while t**b * factor < target:
            t += 1
        while t > 0 and (t-1)**b * factor >= target:
            t -= 1
        return t

    r = q-p
    if (p, q) == (62, 91):
        cutoff = 6*(power(10**6, 1313921, q, r)-1)
    else:
        require((p, q) == (67, 99), "unknown slope")
        cutoff = 6*(power(2, 3, q, 2*r)-1)*(power(10**6, 1109059, p, r)-1)//scale

    def test(vertices, den):
        # Three positive barycentre entries have common denominator 3*den.
        g = [sum(column) for column in zip(*vertices)]
        require(min(g) > 0 and sum(g) == 3*den, "barycentre")
        b = [power(i, 3*den, p, q) for i in g]
        for vertex in vertices:
            u, v, w = [
                -(-(a*(r*l+3*p*x)) // (q*l))
                for l, a, x in zip(g, b, vertex)
            ]
            if sum(power(k, scale, q, r) for k in (u+v, v+w, u+w)) > cutoff:
                return False
        return True

    def add(a, b):
        return tuple(x+y for x, y in zip(a, b))

    def visit(a, b, c, den, depth):
        if test((a, b, c), den):
            return 1, depth
        require(depth < 20, (a, b, c, den))
        u, v, w = add(a, b), add(b, c), add(c, a)
        sub = ((add(a, a), u, w), (u, add(b, b), v), (w, v, add(c, c)), (u, v, w))
        counts = [visit(*t, 2*den, depth+1) for t in sub]
        return 1+sum(k for k, _ in counts), max(d for _, d in counts)

    count, depth = visit((6, 0, 0), (3, 3, 0), (2, 2, 2), 6, 0)
    power.cache_clear()
    return count, depth


def heights(a, b, c, d):
    """exp(n H(X,Y)), exp(n (H(X)+H(Y))) on the symmetric six counts."""
    n = a+2*b+2*c+d
    pair = prod(v**v for v in (a, b, b, c, c, d))
    marginal = prod(v**v for v in (a+b, b+c, c+d))
    return n, Fraction(n**n, pair), Fraction(n**n, marginal)**2


def log_interval(x):
    """Enclose log x by the positive atanh series and a geometric tail."""
    require(x >= 1, "log argument")
    z = (x-1)/(x+1)
    n = 64
    lo = 2*sum(z**(2*k+1)/(2*k+1) for k in range(n))
    return lo, lo + 2*z**(2*n+1)/((2*n+1)*(1-z*z))


def comparisons():
    n, h, s = heights(34, 18, 3, 1)
    require(n == 77 and s < 6**n, "secant position")
    # 30 (b - 2J/3 - h0) < 21 (b - r0)
    require(6**(9*n)*s**21 < Fraction(3, 2)**(20*n)*h**30, "slope < 7/10")
    n, h, s = heights(5575, 3449, 1013, 480)
    require(n == 14979 and s < 6**n, "symbol budget")
    require(6**n < h*Fraction(1313922, 10**6)**n, "symbol upper bound")
    n, h, s = heights(5104, 3379, 1233, 680)
    require(n == 15008 and h**2 > 24**n, "joint entropy")
    require(s < (6*Fraction(1109060, 10**6))**n, "list upper bound")
    a, d = Fraction(14142135623, 10**10), Fraction(14142135624, 10**10)
    require(a*a < 2 < d*d, "root enclosure")
    lo, hi = log_interval(Fraction(6))
    require(lo + a*log_interval(Fraction(1313921, 10**6))[0]
            > Fraction(2177862, 10**6), "price lower bound")
    require(hi + d*log_interval(Fraction(1313922, 10**6))[1]
            < Fraction(2177864, 10**6), "price upper bound")
    return 9


def separation():
    """Center has 6 x 6 slots. Each array row denotes one of three channels."""
    x = ((4, 1, 5, 7, 8, 3), (6, 7, 5, 2, 1, 0), (6, 4, 0, 7, 8, 3))
    y = ((3, 2, 7, 6, 1, 8), (5, 0, 4, 7, 3, 6), (8, 1, 0, 4, 2, 3))
    z = ((1, 2, 1, 0, 2, 0), (1, 1, 2, 0, 2, 0),
         (2, 1, 0, 2, 0, 1), (0, 0, 1, 1, 1, 1),
         (1, 2, 2, 2, 1, 2), (1, 0, 0, 1, 0, 0))
    edges = {(i, j) for i, j in product(range(9), repeat=2)
             if i//3 != j//3 and i%3 != j%3}
    seen = set()
    for a, b in product(range(6), repeat=2):
        c = z[a][b]
        edge = x[c][a], y[c][b]
        require(edge in edges and edge not in seen, "distinct path per slot")
        seen.add(edge)
    require(len(seen) == 36 and seen == edges, "cover")
    # A complete two-letter test submatrix of the full target has four
    # entries on a permutation diagonal. Three bilinear channels cannot supply it.
    square = {0, 1, 3, 4}
    pairs = {(i, j) for i, j in edges if i in square and j in square}
    require(len(pairs) == 4 and len({i for i, j in pairs}) == 4
            and len({j for i, j in pairs}) == 4, "rank test")
    return 38


def binary_rank(rows):
    basis = {}
    for value in rows:
        while value:
            pivot = value & -value
            if pivot in basis:
                value ^= basis[pivot]
            else:
                basis[pivot] = value
                break
    return len(basis)


def cube_rank(extended):
    """Test the rank bound on all binary weights at n=1 and random supports."""
    rng = Random(88036)
    checked = 0
    for n in range(1, 5 if extended else 4):
        words = tuple(product(range(3), repeat=n))
        eligible = [(i, j) for i, a in enumerate(words) for j, b in enumerate(words)
                    if all(u != v for u, v in zip(a, b))]
        for trial in range(64 if n == 1 else (1024 if extended else 48)):
            rows = [0]*len(words)
            for k, (i, j) in enumerate(eligible):
                hit = (trial >> k & 1) if n == 1 else rng.randrange(trial % 9 + 1) == 0
                if hit:
                    rows[i] |= 1 << j
            nnz = sum(r.bit_count() for r in rows)
            require(nnz <= len(rows)*binary_rank(rows), "rank vs matching density")
            checked += 1
    return checked


def coordinate_ranks(extended):
    """Average over all coordinate projections in the rank argument."""
    rng = Random(88037)
    count = 0
    for p, q in product(range(2, 8 if extended else 6), range(1, 5)):
        for _ in range(35 if extended else 8):
            size = rng.randrange(1, p*q+1)
            basis = []
            while len(basis) < size:
                f = rng.randrange(1 << (p*q))
                if binary_rank(basis+[f]) > len(basis):
                    basis.append(f)
            d = rng.randrange(size)
            for r in range(1, p+1):
                masks = [sum(((1 << q)-1) << (q*i) for i in rows)
                         for rows in combinations(range(p), r)]
                total = sum(binary_rank(v & mask for v in basis) for mask in masks)
                require(p*total >= r*size*len(masks), "fractional rank count")
                # A direction already lost on every coordinate projection.
                missing = sum(all(binary_rank([v & m for v in basis[:d]]+[f & m])
                                  == binary_rank(v & m for v in basis[:d])
                                  for m in masks) for f in basis[d:])
                require(r*missing <= (p-r)*d, "all-coordinate loss")
                count += 1
    return count


def check_links88(verbose=False, extended=False):
    first, second = upper_bound(62, 91), upper_bound(67, 99)
    require((first, second) == ((3917, 9), (5409, 9)), "two tangent certificates")
    counts = dict(triangles=first[0]+second[0], comparisons=comparisons(),
                  separation=separation(), cube=cube_rank(extended),
                  projections=coordinate_ranks(extended))
    if verbose:
        print(counts, "triangle sizes and depths", first, second)
    return dict(id="NUM-LINKS-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 link prices, list requirements, assignment vs rank and projection counts")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_links88(True, parser.parse_args().all_pairs))
