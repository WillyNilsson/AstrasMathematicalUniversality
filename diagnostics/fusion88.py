"""V88 exact binary square tests. Standard library only, no price oracle."""

from collections import Counter
from itertools import product
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def det(a):
    # All determinant calls are on the original, constant-size gate.
    if len(a) == 1:
        return a[0][0]
    if len(a) == 2:
        return a[0][0]*a[1][1]-a[0][1]*a[1][0]
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in a[1:]])
               for j, x in enumerate(a[0]) if x)


def step(a):
    # Transpose every 2 by 2 block of the adjugate. For row i,l and
    # column j,k the omitted row is j,l and the omitted column is i,k.
    n = len(a)
    out = []
    for r in range(n):
        row = []
        for c in range(n):
            i, j = c-c%2+r%2, r-r%2+c%2
            row.append((-1)**(i+j)*det([v[:j]+v[j+1:] for v in a[:i]+a[i+1:]]))
        out.append(row)
    return out


def reduced(a, p):
    return all((x-int(r == c)) % p == 0 for r, row in enumerate(a)
               for c, x in enumerate(row))


def test_step(a, p):
    d, b = det(a), step(a)
    require(d % p == 1 and reduced(b, p), "integral dual keeps the identity residue")
    q = len(a)//2
    for i, j, l, k in product(range(q), range(q), range(2), range(2)):
        x = sum(a[2*i+l][t]*b[2*(t//2)+k][2*j+t%2] for t in range(2*q))
        require(x == d*(i == j)*(l == k), "one common two-slot vector")
    return d, b


def twist(a):
    # Conjugate the vertical basis by e0 -> e1, e1 -> -e0.
    return [[(-1)**(i+j)*a[i ^ 1][j ^ 1] for j in range(len(a))]
            for i in range(len(a))]


def append_gate(s, a, m, prev, scalar, p):
    # S_{m-1} has vertical size m. Multiply by a new vertical 2-space.
    # Require the quotient of every column to depend only on total ones.
    q = len(a)//2
    out = [[0]*(q*(m+1)) for _ in range(q*(m+1))]
    for i, j in product(range(q), repeat=2):
        def column(k, t):
            return [[sum(s[m*i+l][m*h+k]*a[2*h+r][2*j+t]
                         for h in range(q)) for r in range(2)] for l in range(m)]

        def project(col):
            return [((col[l][0] if l < m else 0)+(col[l-1][1] if l > 0 else 0))
                    for l in range(m+1)]
        for k in range(m+1):
            v = project(column(min(k, m-1), int(k == m)))
            if 0 < k < m:
                plus, minus = column(k-1, 1), column(k, 0)
                require(v == project(plus), "quotient independent of the last letter")
                # The kernel basis vector is [k-1] tensor e1 - [k] tensor e0.
                for l, r in product(range(m), range(2)):
                    idx = l-1+r
                    expected = 0 if not 0 <= idx < m-1 else (
                        (2*r-1)*scalar*prev[(m-1)*i+idx][(m-1)*j+k-1])
                    require(plus[l][r]-minus[l][r] == expected, "the lower-degree block")
            for l, x in enumerate(v):
                out[(m+1)*i+l][(m+1)*j+k] = x
    require(reduced(out, p), "quotient remains nonsingular by reduction")
    return out


def chain(a, p, depth):
    q = len(a)//2
    s = [[int(i == j) for j in range(q)] for i in range(q)]
    prev, scalar = None, None
    for m in range(1, depth+1):
        d, b = test_step(a, p)
        prev, s = s, append_gate(s, a if m % 2 else twist(a), m, prev, scalar, p)
        a, scalar = b, d


def crossing():
    # Order of the matrix is (i,l) versus (j,k). Tensor order is i,j,k,l.
    a = [[0]*4 for _ in range(4)]
    for i, j, k, l in product(range(2), repeat=4):
        shifted = int(i == k and j == l)+int(i != l and j != k)
        expected = int(i == j and k == l)+2*int(i == k and j == l and i != j)
        sign_form = (-1)**(i+k)*(2*int(i == k and j == l)-int(i == j and k == l))
        require(shifted == expected == sign_form, "W2 changes of basis")
        a[2*i+l][2*j+k] = expected
    return a


def check_fusion88(verbose=False, full=False):
    rng, counts = Random(88031), Counter()
    a = crossing()
    chain(a, 2, 6 if full else 3)
    counts["W2"] += 1
    # The swap is invertible but its next dual has rank one.
    swap = [[int(i == k and j == l) for j, k in product(range(2), repeat=2)]
            for i, l in product(range(2), repeat=2)]
    require(det(swap) == -1 and det(step(swap)) == 0, "one full flattening is insufficient")
    counts["negative"] += 1
    for p in ((2, 3, 5) if full else (2, 3)):
        for q in (2, 3):
            depth = (6 if q == 2 else 4) if full else 2
            for _ in range(20 if full else 1):
                a = [[int(i == j)+p*rng.randrange(-3, 4) for j in range(2*q)]
                     for i in range(2*q)]
                chain(a, p, depth)
                counts["chain"] += 1
    for mask in (range(1 << 16) if full else (0, 1, 67, 902, 43729, 65535)):
        a = [[int(i == j)+2*((mask >> (4*i+j)) & 1) for j in range(4)] for i in range(4)]
        test_step(a, 2)
        counts["two-letter"] += 1
    if verbose:
        print(counts)
    return dict(id="NUM-FUSION-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 explicit adjugates, common two-slot vectors, binary quotient "
                            "and lower block. No numerical evaluation of a preflat")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_fusion88(True, parser.parse_args().all_pairs))
