"""Small exact checks for the three hand arguments in research/v88/limits.md.

Trine words and polynomial coefficients are over F_2. Bit j is coefficient j.
Run with python3 -B diagnostics/limits88.py. No external dependencies.
"""

from itertools import product
from math import comb

if __package__:
    from .line87 import require
else:
    from line87 import require


def basis(vectors):
    """Echelon basis of a list of binary rows."""
    pivots = {}
    for x in vectors:
        while x:
            col = x.bit_length() - 1
            if col not in pivots:
                pivots[col] = x
                break
            x ^= pivots[col]
    return tuple(pivots.values())


def kronecker(x, y, width_y):
    return sum(y << (i * width_y) for i in range(x.bit_length()) if (x >> i) & 1)


def trines(n):
    rows = (1,)
    for _ in range(n):
        rows = tuple(kronecker(x, y, 2) for x in rows for y in [1, 2, 3])
    return rows


def shell():
    n = 2
    words = trines(n)
    labels = tuple(product(range(3), repeat=n))
    for target, label in enumerate(labels):
        tests = [
            phi
            for phi in words
            if (phi & words[target]).bit_count() % 2 == 1
        ]
        require(len(tests) == 2**n, "len(tests) == 2**n")
        for atom, other in enumerate(labels):
            h = sum(a != b for a, b in zip(label, other))
            hit = sum((phi & words[atom]).bit_count() % 2 for phi in tests)
            require(hit == 2 ** (n - h), "hit == 2 ** (n - h)")

    spanning = 0
    for mask in range(1 << len(words)):
        # Exact minimum expansion lengths for every represented vector.
        best = {0: 0}
        for j, atom in enumerate(words):
            if (mask >> j) & 1:
                for x, cost in tuple(best.items()):
                    best[x ^ atom] = min(best.get(x ^ atom, 100), cost + 1)
        if all(x in best for x in words):
            spanning += 1
            q = max(best[x] for x in words)
            for r in range(1, n + 2):
                count = sum(comb(n, b) for b in range(r))
                require(3**n * (2**r - q) <= mask.bit_count() * count * 2**r, "3**n * (2**r - q) <= mask.bit_count() * count * 2**r")
    return spanning


def coefficients():
    counts = []
    for n in range(1, 5):
        words = trines(n)
        require(len(basis(words)) == 2**n, "len(basis(words)) == 2**n")
        square = [kronecker(w, w, 2**n) for w in words]
        require(len(basis(square)) == 3**n, "len(basis(square)) == 3**n")
        # The values on the binary subcube determine all others by the line rule.
        minimum = min(
            sum((f & w).bit_count() % 2 for w in words) for f in range(1, 1 << (2**n))
        )
        require(minimum == 2**n, "minimum == 2**n")
        counts.append(minimum)
    return counts


def poly_mul(x, y):
    """Formal product in F_2[t], with no truncation."""
    out = 0
    while x:
        if x & 1:
            out ^= y
        y <<= 1
        x >>= 1
    return out


def product_dim(a, b):
    return len(basis(poly_mul(x, y) for x in a for y in b))


def growth():
    # Exhaust all nonzero subspaces of the 4-dimensional polynomial space.
    spaces = {frozenset({0})}
    for v in range(1, 16):
        for space in tuple(spaces):
            spaces.add(space.union(x ^ v for x in space))
    require(len(spaces) == 67, "len(spaces) == 67")
    bases = [basis(space) for space in spaces if len(space) > 1]
    count = 0
    for a in bases:
        squares = product_dim(a, a)
        for b in bases:
            m = product_dim(a, b)
            require(m >= len(b) and m * m >= len(b) * squares, "m >= len(b) and m * m >= len(b) * squares")
            count += 1
    return count


def check_limits88(verbose=False):
    a, b, c = shell(), coefficients(), growth()
    require((a, b, c) == (328, [2, 4, 8, 16], 4356), (a, b, c))
    if verbose:
        print("Spanning lists, minimum supports, ordered subspace pairs", a, b, c)
    return dict(
        id="NUM-LIMITS-088",
        kind="research",
        status="passed",
        cases_checked=a+len(b)+c,
        description="V88 finite controls on sparse product lists and interpolation spaces",
    )


if __name__ == "__main__":
    print(check_limits88(True))
