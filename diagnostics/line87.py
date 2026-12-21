"""Small exact computations for V87. Standard library only, no theorem oracle."""

from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product
from math import gcd


def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def transpose(a):
    return [list(row) for row in zip(*a)]


def multiply(a, b):
    cols = transpose(b)
    require(len(a[0]) == len(b), "matrix shapes")
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in a]


def det(a):
    """Fraction-free elimination with row pivots for integer inputs."""
    m = [list(row) for row in a]
    n = len(m)
    if n == 0:
        return 1
    sign = previous = 1
    for i in range(n-1):
        k = next((k for k in range(i, n) if m[k][i]), None)
        if k is None:
            return 0
        if k != i:
            m[i], m[k] = m[k], m[i]
            sign = -sign
        for r in range(i+1, n):
            for c in range(i+1, n):
                val = m[i][i]*m[r][c] - m[r][i]*m[i][c]
                require(val % previous == 0, "nonintegral Bareiss step")
                m[r][c] = val // previous
        previous = m[i][i]
    return sign*m[-1][-1]


def minors(a, size):
    for rows in combinations(range(len(a)), size):
        for cols in combinations(range(len(a[0])), size):
            yield det([[a[i][j] for j in cols] for i in rows])


def ordp(n, p):
    n = abs(n)
    require(n and p >= 2, "valuation of zero or invalid prime")
    v = 0
    while n % p == 0:
        v += 1
        n //= p
    return v


def adjugate(a):
    n = len(a)
    return [[(-1)**(i+j)*det([row[:i]+row[i+1:] for row in a[:j]+a[j+1:]])
             for j in range(n)] for i in range(n)]


def relative_orders(f, g, p):
    """Sorted valuations of the elementary divisors of g times inverse f."""
    a = multiply(g, adjugate(f))
    partial = [ordp(gcd(*minors(a, j)), p) for j in range(1, len(f)+1)]
    shift = ordp(det(f), p)
    return [y-x-shift for x, y in zip([0]+partial, partial)]


def increments(a, order, p):
    """Flag degrees from full exterior powers of prefix columns."""
    d = [0]*len(order)
    previous = 0
    for i, index in enumerate(order, 1):
        part = [[row[j] for j in order[:i]] for row in a]
        current = ordp(gcd(*minors(part, i)), p)
        d[index] = current-previous
        previous = current
    return d


def pencil(b, switch=False):
    """Nonzero entries are (integer coefficient, variable index)."""
    return [[(1, 0), None, None],
            [(b if switch else 1, 1), (1 if switch else b, 1), None],
            [None, (1, 2), (1, 3)]]


def flatten(a, axis):
    r, s = len(a), len(a[0])
    labels = 1+max(x[1] for row in a for x in row if x)
    shape = (r, labels, s)
    indices = [i for i in range(3) if i != axis]
    matrix = [[0]*(shape[indices[0]]*shape[indices[1]]) for _ in range(shape[axis])]
    for i, row in enumerate(a):
        for j, value in enumerate(row):
            if value:
                factor, label = value
                x = (i, label, j)
                matrix[x[axis]][x[indices[0]]*shape[indices[1]]+x[indices[1]]] = factor
    return matrix


def blowup_polynomial(a, size):
    """Expand the determinant as a sparse commutative polynomial.

    Matrix entries of the substitutions are independent indeterminates. Each
    state stores the signed coefficients for one used-column set. This code
    neither assumes triangularity nor substitutes a precomputed determinant.
    """
    dp = {(0, ()): 1}
    for i in range(len(a)*size):
        row = a[i//size]
        nxt = {}
        for (used, word), coefficient in dp.items():
            for j in range(len(row)*size):
                entry = row[j//size]
                if not entry or used & (1 << j):
                    continue
                factor, label = entry
                atom = (label*size+i % size)*size+j % size
                monomial = tuple(sorted(word+(atom,)))
                key = (used | (1 << j), monomial)
                sign = -1 if (used >> j).bit_count() % 2 else 1
                nxt[key] = nxt.get(key, 0) + sign*factor*coefficient
        dp = {k: v for k, v in nxt.items() if v}
    return {word: v for (columns, word), v in dp.items()}


def evaluate_pencil(a, blocks):
    k = len(blocks[0])
    out = []
    for row in a:
        for i in range(k):
            out.append([0 if x is None else x[0]*blocks[x[1]][i][j]
                        for x in row for j in range(k)])
    return out


# A subspace of F_2^n is a sorted tuple of its elements as bit masks.
# Direct enumeration checks the pivot-order argument independently.
@lru_cache(None)
def binary_spaces(n):
    spaces = {(0,)}
    queue = [(0,)]
    for current in queue:
        for v in range(1, 1 << n):
            if v not in current:
                nxt = tuple(sorted(current+tuple(v ^ x for x in current)))
                if nxt not in spaces:
                    spaces.add(nxt)
                    queue.append(nxt)
    return tuple(sorted(spaces))


@lru_cache(None)
def binary_basis(space):
    out = []
    span = {0}
    for v in space:
        if v not in span:
            out.append(v)
            span |= {u ^ v for u in span}
    return tuple(out)


@lru_cache(None)
def coordinate_bases(space, n):
    dim = len(space).bit_length()-1
    return tuple(indices for indices in combinations(range(n), dim)
                 if len({v & sum(1 << i for i in indices) for v in space}) == len(space))


@lru_cache(None)
def masses(weights, space):
    values = [sum(weights[i] for i in idx) for idx in coordinate_bases(space, len(weights))]
    return min(values), max(values)


def apply_binary(a, v, n):
    """Bits of a are in input-coordinate blocks of length n."""
    out = 0
    while v:
        i = (v & -v).bit_length()-1
        out ^= (a >> (n*i)) & ((1 << n)-1)
        v &= v-1
    return out


def relation(matrices, n):
    """Tabulate all pairs U, span of matrix images of U."""
    table = []
    for space in binary_spaces(n):
        image = {0}
        for a in matrices:
            for v in binary_basis(space):
                y = apply_binary(a, v, n)
                if y not in image:
                    image |= {x ^ y for x in image}
        table.append((space, tuple(sorted(image))))
    return tuple(table)


def expands(table, w, z):
    return all(masses(w, u)[0]*sum(z) <= masses(z, v)[1]*sum(w) for u, v in table)


@lru_cache(None)
def kron_binary(a, b):
    out = 0
    for i, j, k, l in product(range(2), repeat=4):
        if (a >> (2*i+j)) & (b >> (2*k+l)) & 1:
            out |= 1 << (4*(2*i+k)+2*j+l)
    return out


def poly_trim(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def poly_add(a, b, sign=1):
    return poly_trim([(a[i] if i < len(a) else 0)+sign*(b[i] if i < len(b) else 0)
                      for i in range(max(len(a), len(b)))])


def poly_mul(a, b):
    out = [0]*(len(a)+len(b))
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return poly_trim(out)


def derivative(a):
    return poly_trim([i*x for i, x in enumerate(a) if i])


def poly_gcd(a, b):
    while b:
        while a and len(a) >= len(b):
            term = (0,)*(len(a)-len(b))+(Fraction(a[-1], b[-1]),)
            a = poly_add(a, poly_mul(term, b), -1)
        a, b = b, a
    return tuple(Fraction(t, a[-1]) for t in a)


def poly_det(a):
    return poly_add(poly_mul(a[0][0], a[1][1]), poly_mul(a[0][1], a[1][0]), -1)
