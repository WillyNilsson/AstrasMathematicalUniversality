"""V88, rank counts for the three links, using exact binary and rational checks."""

from fractions import Fraction
from itertools import combinations, product
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def pivots(rows):
    """Return original row indices and an invertible set of column indices."""
    basis = {}
    indices = []
    for i, v in enumerate(rows):
        while v:
            bit = v & (-v)
            if bit in basis:
                v ^= basis[bit]
            else:
                basis[bit] = v
                indices.append(i)
                break
    return indices, sum(basis)


def rank(rows):
    return len(pivots(rows)[0])


def transpose(rows, n):
    result = [0]*n
    for i, row in enumerate(rows):
        while row:
            bit = row & -row
            result[bit.bit_length()-1] |= 1 << i
            row ^= bit
    return result


def reconstruct(rows, piv, values):
    """Reconstruct from rows and the entries in the pivot columns only."""
    basis = {}
    for value in rows:
        k = value & piv
        while k:
            bit = k & -k
            if bit in basis:
                value ^= basis[bit]
                k = value & piv
            else:
                basis[bit] = value
                break
        require(k != 0, "pivot intersection singular")
    out = []
    for k in values:
        v = 0
        while k:
            vec = basis[k & -k]
            v ^= vec
            k ^= vec & piv
        out.append(v)
    return out


def strip(rows, support, blocks, degree, s):
    """Recover one strip, record its group ranks, free entries and extra entries."""
    data = [0]*len(rows)
    total = first = extra = 0
    for mask in blocks:
        cols = [row & mask for row in rows]
        chosen, piv = pivots(cols)
        b = len(chosen)
        total += b
        first += sum((support[i] & mask).bit_count() for i in chosen)
        extra += sum((row & piv).bit_count() for row in support)
        part = reconstruct([cols[i] for i in chosen], piv, [v & piv for v in rows])
        data = [x | y for x, y in zip(data, part)]
    require(data == rows, "strip reconstruction")
    require(first*degree <= total*max((w.bit_count() for w in support), default=0),
            "free prefix entries")
    n = sum(b.bit_count() for b in blocks)
    m = max((w.bit_count() for w in support), default=0)
    require(extra**3*n**4 <= (n*m)**3*(s*total)**2, "rectangle bound")
    return total, extra


def graph(n):
    words = tuple(product(range(3), repeat=n))
    rows = [sum(1 << j for j, v in enumerate(words) if all(i != k for i, k in zip(u, v)))
            for u in words]
    masks = []
    for k in range(n+1):
        block = 3**(n-k)
        masks.append([((1 << block)-1) << (b*block) for b in range(3**k)])
    return rows, masks


def verify_matrix(rows, support, blocks):
    N = len(rows)
    m = support[0].bit_count()
    cols = transpose(rows, N)
    I, J = pivots(rows)
    s = len(I)
    left = [rows[i] for i in I]
    right = [cols[j] for j in range(N) if J >> j & 1]
    require(s == len(right), "wrong number of pivots")
    left_support = [support[i] for i in I]
    right_support = [support[j] for j in range(N) if J >> j & 1]
    count = 0
    for k, masks in enumerate(blocks):
        b, eb = strip(left, left_support, masks, 2**k, s)
        a, ea = strip(right, right_support, masks, 2**k, s)
        require(a == sum(rank(v & mask for v in cols) for mask in masks), "row rank")
        require(b == sum(rank(v & mask for v in rows) for mask in masks), "column rank")
        require(a+b <= (2**k+1)*s, "slab rank")
        require((ea+eb)**3*N <= 2*(2**k+1)**2*s**4*m**3, "total extra entries")
        count += 1
    require(reconstruct(left, J, [v & J for v in rows]) == rows, "full reconstruction")
    return count


def matrix_tests(extended):
    rng = Random(88038)
    count = 0
    for n in range(1, 5 if extended else 4):
        support, blocks = graph(n)
        N = len(support)
        if n == 1:
            edges = [(i, j) for i, j in product(range(3), repeat=2) if i != j]
            for t in range(64):
                rows = [0]*3
                for k, (i, j) in enumerate(edges):
                    if t >> k & 1:
                        rows[i] |= 1 << j
                count += verify_matrix(rows, support, blocks)
        for t in range(112 if extended else 16):
            selected = rng.randrange(1, N+1)
            rows = [v & rng.getrandbits(N) if j < selected else 0
                    for j, v in enumerate(support)]
            if t % 2:
                rows = transpose(rows, N)
            count += verify_matrix(rows, support, blocks)
        for j in range(N):
            rows = [0]*N
            rows[j] = support[j]
            require(rank(rows) == 1, "one full row")
            require(sum(rank(v & mask for v in rows) for mask in blocks[-1]) == 2**n,
                    "sharp example")
            count += 1
    return count


def pairing_tests(extended):
    # All five subspaces of the binary plane, with the zero vector included.
    spaces = [set((0,)), {0, 1}, {0, 2}, {0, 3}, set(range(4))]
    dims = [0, 1, 1, 1, 2]
    choices = [(s, sum(dims[j] for j in s)) for s in product(range(5), repeat=3)
               if len(set.intersection(*(spaces[i] for i in s))) == 1]
    count = 0
    counts = [0]*3
    for u, v in product(range(4), repeat=2):
        pairing = [0, u, v, u ^ v]
        r = rank([u, v])
        ranks = [[rank(sum(((pairing[x] & y).bit_count() & 1) << index
                           for index, y in enumerate(sorted(B))) for x in A)
                  for B in spaces] for A in spaces]
        for X, a in choices:
            for Y, b in choices:
                if any(ranks[i][j] for i, j in zip(X, Y)):
                    continue
                total = sum(ranks[i][j] for i in X for j in Y)
                require(a+b <= 2*(4-r)+r, "one-coordinate bound")
                require(2*(a+b)-total <= 4*(4-r), "degenerate pairing")
                counts[r] += 1
                count += 1
    require(all(counts), "all ranks exercised")
    # Independent check of the subspace distance inequality for unequal alphabet sizes.
    for l in range(2, 7 if extended else 5):
        for family in product(spaces, repeat=l):
            distance = sum(rank(a | b)-rank(a & b) for a, b in combinations(family, 2))
            span = rank(set.union(*family))
            inter = rank(set.intersection(*family))
            require(distance >= (l-1)*(span-inter), "distance sum")
            count += 1
    return count, counts


def profile_tests(extended):
    count = 0
    # All one- and two-letter subsets. For three letters use a deterministic sample.
    rng = Random(88039)
    for n in range(1, 4):
        support, _ = graph(n)
        N = len(support)
        trials = range(1 << N) if n < 3 else (rng.getrandbits(N) for _ in range(
            2048 if extended else 128))
        for t in trials:
            neighbors = 0
            for i, row in enumerate(support):
                if t >> i & 1:
                    neighbors |= row
            # Evaluate the graph recursion by a lower bound with rational endpoints.
            x = Fraction(t.bit_count(), N)
            base, scale = Fraction(0), Fraction(1)
            for _ in range(32):
                if x < Fraction(1, 3):
                    x *= 3
                    scale *= Fraction(2, 3)
                else:
                    x = (3*x-1)/2
                    base += 2*scale/3
                    scale /= 3
                if x in (0, 1):
                    base += x*scale
                    break
            require(base*N <= neighbors.bit_count(), "neighborhood profile")
            count += 1
    # Both endpoints of every finite prefix give lower approximants to the
    # support of the graph. Use an exact finite list of candidate ratios.
    vertices = {(0, 0), (1, 1)}
    for depth in range(1, 14 if extended else 9):
        den = 3**(depth-1)
        vertices = {(x, 2*y) for x, y in vertices} | {
            (den+2*x, 2*den+y) for x, y in vertices}
        for A, B in ((1, 1), (2, 1), (3, 1), (7, 3), (15, 2), (121, 3)):
            j = 0
            while A > (2 << j)*B:
                j += 1
            ceiling = Fraction(A) + Fraction(4*B*2**j-A, 7*3**j)
            actual = max(A*(3*den-x)+B*y for x, y in vertices)
            other = max(B*(3*den-x)+A*y for x, y in vertices)
            require(actual == other and actual <= 3*den*ceiling, "envelope symmetry")
            require(3*den*ceiling-actual <= (A+B)*2**depth, "prefix convergence")
            count += 1
    return count


def ratios():
    factor = Fraction(1000649, 10**6)
    require(factor**249 < 2 and Fraction(2, 2**11) < Fraction(1, 1000), "rounding")
    for t in (Fraction(3, 1000), Fraction(4, 1000)):
        gap = 1-5*t/4-factor*(1-t)**2
        require(gap > 0 and gap**3 > 50*t**4, "uniform gap")
    return 3


def check_slabs88(verbose=False, extended=False):
    pairs, levels = pairing_tests(extended)
    counts = dict(pairings_and_distances=pairs, strips=matrix_tests(extended),
                  profile=profile_tests(extended), ratios=ratios())
    if verbose:
        print(counts, "pairing totals by rank", levels)
    return dict(id="NUM-SLABS-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 rank splits, pivot reconstruction, observer profile and dimension ratios")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_slabs88(True, parser.parse_args().all_pairs))
