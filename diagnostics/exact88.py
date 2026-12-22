"""V88, exact checks of support polynomials and elementary column balancing."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import factorial, prod
from random import Random

if __package__:
    from .line87 import require
    from .short88 import alternatives
    from .walsh88 import certificate, sign
else:
    from line87 import require
    from short88 import alternatives
    from walsh88 import certificate, sign


def scaled(F, v):
    rows = [sum(x*y for x, y in zip(row, v)) for row in F]
    require(min(rows) > 0, "zero row")
    cost = Fraction(prod(rows), prod(v))
    require(cost >= prod(F[i][i] for i in range(len(v))) > 0, "diagonal")
    A = [[Fraction(x*y, t) for x, y in zip(row, v)] for row, t in zip(F, rows)]
    require(all(sum(row) == 1 for row in A), "row sum")
    return cost, A


def balance(F, q, tally):
    # v can be kept integral by a common rescaling at each update.
    d = (q-1)/(2*q)
    factor = (1-d)*(1+d*q)
    require(factor > 1, factor)
    # Take out the leading binary exponent of each positive diagonal
    # entry. The common shift keeps all v integral, even in the 512-bit
    # cancellation controls. All comparisons below remain exact.
    diag = [F[i][i].bit_length() for i in range(len(F))]
    v = [1 << (max(diag)-e) for e in diag]
    old, A = scaled(F, v)
    for step in range(5000):
        cols = list(map(sum, zip(*A)))
        if max(cols) <= q:
            tally["balanced"] += 1
            return A
        j = cols.index(max(cols))
        v = [w*(d.denominator-(i == j)*d.numerator) for i, w in enumerate(v)]
        new, B = scaled(F, v)
        require(new*(1-d) == old*prod(1-d*row[j] for row in A), "ratio")
        require(new*factor <= old, (step, old, new))
        old, A = new, B
        tally["decreases"] += 1
    raise AssertionError("excessive balancing steps")


def mask_check(r, bits, tally):
    terms = certificate(r)
    N = 4**r
    if bits:
        # Force two huge exact cancellations. Each copy is still a scaled
        # row permutation of the Walsh table times a column multiplier.
        a = [(-1)**i*(2**bits+i) for i in range(N)]
        b = [2*i+1 for i in range(N)]
        for t in (1, -1):
            terms.append((list(reversed(range(N))), [t*u for u in a], b))
    m = len(terms)
    require(N <= (m*(2 << m)**m*factorial(m))**2, "dimension")
    words = list(product((-1, 1), repeat=m))
    F, reads, tables = [], [], []
    for y in range(N):
        def form(x, w):
            return 1-sum(s*a[x]*b[y] for s, (_, a, b) in zip(w, terms))

        good = [w for w in words if form(y, w) == 0]
        bad = [w for w in words if form(y, w) != 0]
        c, _ = alternatives(good, m)
        require(good and c is not None, (y, good))
        H = [tuple(sign(p[x], y) for p, _, _ in terms) for x in range(N)]
        all_rows, _ = alternatives(H, m)
        if all_rows is None:
            tally["inconsistent columns"] += 1
        col = []
        for x, w in enumerate(H):
            require(form(x, w) == 0, (x, y))
            f = prod(form(x, v) for v in bad)**2
            require(x != y or f > 0, "positive diagonal")
            if f:
                require(w in good and sum(a*b for a, b in zip(c, w)) == 1, (x, y, w))
                tally["positive"] += 1
            else:
                tally["eliminated"] += 1
            col.append(f)
        F.append(col)
        reads.append(c)
        tables.append(H)
    # Use the same columnwise support with a row-normalized weighting.
    A = balance(list(zip(*F)), Fraction(2), tally)
    for k in range(m):
        u = [sum(A[x][y]*tables[y][x][k] for x in range(N)) for y in range(N)]
        require(sum(abs(u[y]*reads[y][k]) for y in range(N)) <= N*factorial(m),
                "entrywise control")
    require(sum(A[x][y]*sum(a*b for a, b in zip(tables[y][x], reads[y]))
                for x in range(N) for y in range(N)) == N, "reading")


def check_exact88(verbose=False, large=False):
    tally = Counter()
    rng = Random(880267)
    for r, bits in [(1, 0), (1, 50), (2, 0)]+([(1, 512), (2, 40)] if large else []):
        mask_check(r, bits, tally)
    sizes = range(2, 9 if large else 6)
    for n in sizes:
        cases = [[[int(i == j or j == 0) for j in range(n)] for i in range(n)]]
        for _ in range(20 if large else 4):
            cases.append([[rng.choice((0, 0, 3, 5, 23))+int(i == j) for j in range(n)]
                          for i in range(n)])
        for F in cases:
            for q in (Fraction(2), Fraction(5, 4)):
                A = balance(F, q, tally)
                for _ in range(5 if large else 2):
                    u = [rng.randint(-30, 30) for _ in range(n)]
                    lhs = sum(sum(a*b for a, b in zip(u, col))**2 for col in zip(*A))
                    require(lhs <= q*sum(a*a for a in u), "energy")
                    tally["energy"] += 1
    require(all(tally[name] for name in ("inconsistent columns", "eliminated",
                "positive", "balanced", "decreases", "energy")), tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-EXACT-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 polynomial support and near balancing for "
                            "arbitrarily scaled exact sign decompositions")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_exact88(True, parser.parse_args().large))
