"""v39 exact tests with Python's standard library."""
from fractions import Fraction as Q
from random import Random
from itertools import product, combinations


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def span(rows):
    basis = {}
    for z in rows:
        while z:
            p = z.bit_length()-1
            if p not in basis:
                basis[p] = z
                break
            z ^= basis[p]
    return len(basis)


def xor(items):
    z = 0
    for v in items:
        z ^= v
    return z


def nullspace(columns):
    pivots, out = {}, []
    for i, col in enumerate(columns):
        tag = 1 << i
        while col:
            j = col.bit_length()-1
            if j not in pivots:
                pivots[j] = col, tag
                break
            v, w = pivots[j]
            col ^= v
            tag ^= w
        if not col:
            out.append(tag)
    return out


# Matrices are tuples of columns encoded as binary integers.
S = ((0,), (0,))
X = ((2, 0), (0, 0))
Y = ((0, 0), (2, 0))
A = ((2, 0, 0), (4, 0, 0))
D = ((0, 1, 0), (0, 0, 1))
TYPES = (S, X, Y, A, D)
DUAL = (0, 1, 2, 4, 3)


def direct_sum(ids):
    out = [[], []]
    for i in ids:
        base = len(out[0])
        for a in range(2):
            out[a].extend(v << base for v in TYPES[i][a])
    return out


def tensor_rank(M, N):
    # Evaluate all matrix units on top cycles modulo bottom boundaries.
    m, n = len(M[0]), len(N[0])
    def boundary(i, j, a):
        return xor(1 << (u*n+j) for u in range(m) if M[a][i] >> u & 1) ^ (N[a][j] << (i*n))
    cols = [[boundary(i, j, a) for i in range(m) for j in range(n)] for a in range(2)]
    top = nullspace([x | (y << (m*n)) for x, y in zip(*cols)])
    bottom = cols[0]+cols[1]
    sub = [v << (k*m*n) for v in bottom for k in range(len(top))]
    responses = []
    for i, j in product(range(m), repeat=2):
        responses.append(xor(((v >> (i*n)) & ((1 << n)-1)) << (j*n+k*m*n)
                             for k, v in enumerate(top)))
    return span(sub+responses)-span(sub)


def detector_tests():
    from itertools import combinations_with_replacement
    sources = [s for d in (1, 2, 3) for s in combinations_with_replacement(range(5), d)]
    probes = [s for d in range(1, 6) for s in combinations(range(5), d)]
    sources.append((3, 3, 3, 3, 0, 0))
    total = 0
    for source in sources:
        M = direct_sum(source)
        m = len(M[0])
        identity = tuple(1 << i for i in range(m))
        # Dimension of the commutant via simultaneous linear equations.
        def equations(i, j):
            return sum(((M[a][j] << (m*i)) ^
                        xor(identity[j] << (m*u) for u in range(m) if M[a][u] >> i & 1))
                       << (a*m*m) for a in range(2))
        dim = m*m-span(equations(i, j) for i, j in product(range(m), repeat=2))
        need = {DUAL[i] for i in source}
        for probe in probes:
            r = tensor_rank(M, direct_sum(probe))
            require((r == dim) == need.issubset(probe), (source, probe, r, dim))
            total += 1
    return total


LENGTHS = (4, 3, 2, 1)
N = sum(LENGTHS)
START = tuple(sum(LENGTHS[:i]) for i in range(len(LENGTHS)))
ZERO = (0,)*N


def shift(x):
    return tuple(0 if i in START else x[i-1] for i in range(N))


def unit(j):
    return tuple(int(i == j) for i in range(N))


def combine(coef, vectors):
    return tuple(sum(c*t for c, t in zip(coef, col)) for col in zip(*vectors))


def instance(seed):
    # Blocks send each first vector to a vector killed by the required shift power.
    rng = Random(seed)
    cols = []
    for width in LENGTHS:
        v = tuple(rng.randrange(-9, 10)
                  if size-i <= width else 0
                  for size in LENGTHS for i in range(size))
        for _ in range(width):
            cols.append(v)
            v = shift(v)
        require(v == ZERO, width)
    return lambda x: combine(x, cols)


def packet(t):
    return combine([t**i for i in range(4)], [unit(j) for j in START])


def interpolate(sample):
    columns = [ZERO]*4
    for t, response in sample:
        poly = [Q(1)]
        for u, _ in sample:
            if u == t:
                continue
            poly = [(a-u*b)/(t-u) for a, b in zip([Q(0)]+poly, poly+[Q(0)])]
        columns = [combine([1, a], [old, response]) for a, old in zip(poly, columns)]
    return columns


def decode(data, errors):
    for sample in combinations(data, 4):
        seeds = interpolate(sample)
        if sum(combine([t**i for i in range(4)], seeds) != y for t, y in data) > errors:
            continue
        cols = []
        for v, width in zip(seeds, LENGTHS):
            for _ in range(width):
                cols.append(v)
                v = shift(v)
            require(v == ZERO, 'not a commuting candidate')
        return cols
    raise AssertionError('no fit')


def benchmark():
    count = 0
    for seed in range(17):
        op = instance(seed)
        truth = [op(unit(j)) for j in range(N)]
        require(all(shift(op(unit(i))) == op(shift(unit(i))) for i in range(N)), seed)
        data = [(t, op(packet(t))) for t in range(6)]
        require(decode(data[:4], 0) == truth, seed)
        count += 1
        for bad in range(6):
            rows = data.copy()
            rows[bad] = bad, tuple(y+i+1 for i, y in enumerate(data[bad][1]))
            require(decode(rows, 1) == truth, (seed, bad))
            count += 1
    # Without the promise, column 1 can change invisibly.
    require(all(packet(t)[1] == 0 for t in range(6)), 'negative control')
    return count


def check_blocks39():
    n, m = detector_tests(), benchmark()
    print('Module/probe pairs and operator recovery cases:', n, m)
    return dict(id='NUM-BLOCKS-039', kind='research', status='passed',
                description='Direct tensor-image ranks and full operator recovery',
                cases_checked=n+m)


if __name__ == '__main__':
    print(check_blocks39())
