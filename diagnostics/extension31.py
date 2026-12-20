"""Finite exact diagnostics for v31. Standard library only."""
from fractions import Fraction as Q
from itertools import combinations
from math import gcd, prod, isqrt

# Primitive conic triples found by PARI qfsolve, checked below.
BASE, AUX = [[54, 56, -1], [-45, -32, -1], [6, 16, -1], [-3, -23, -2]], [[2, -5, -1], [4, -11, -1], [-4, 19, -1], [4, 1, -1], [8, -5, -1]]
TABLE = [
    (257, [[808, 950, -1], [-893, -904, -1], [-74, -40, 1], [-31, 125, 2]]),
    (409, [[912, 1282, -1], [817, 312, 1], [158, -528, -1], [106, 552, -5]]),
    (761, [[-2144, -94, -1], [-1075, -92, 1], [253, -67, 2], [-122, -176, 5]]),
    (769, [[2022, 752, -1], [1497, 1468, 1], [-202, 648, -1], [122, 1128, 1]]),
    (937, [[2360, 318, -1], [-1191, -40, 1], [-142, -96, -1], [-134, 72, 5]]),
    (977, [[1450, 1952, -1], [-1217, 76, -1], [-694, 2800, -1], [55, 59, 2]]),
    (1481, [[-2824, 994, -1], [1525, 412, 1], [353, 97, -2], [-182, 656, 5]]),
    (1657, [[-3008, -990, -1], [-1617, 464, 1], [-258, -736, -1], [81, -365, 2]]),
    (1801, [[-3234, -664, -1], [-1941, 1444, -1], [-290, 888, -1], [422, -3576, 5]]),
    (1889, [[3112, 1322, -1], [-1693, -128, 1], [-730, 2896, -1], [-206, -752, -5]]),
    (1913, [[-2770, -1976, -1], [-1837, 980, 1], [-514, -1952, 1], [50, 304, -1]]),
    (2089, [[-2952, 1982, -1], [-1783, -192, 1], [-270, 704, 1], [-278, 1824, 5]]),
    (2297, [[3490, -1312, -1], [-2897, -3136, 1], [503, -1015, 2], [91, 335, 2]]),
    (2393, [[-3790, -344, -1], [-2141, -1388, -1], [226, 128, 1], [214, 88, -5]]),
    (2617, [[-2530, -3072, -1], [-2289, 1600, -1], [366, -1160, 1], [-171, 1375, 2]]),
    (2801, [[-3766, -1664, -1], [2321, 1516, 1], [485, -101, 2], [166, -1504, -1]]),
    (2857, [[3720, -1858, -1], [2871, -2800, -1], [-462, 1616, 1], [-50, -168, 1]]),
    (3001, [[3936, -1634, -1], [-2625, 2168, 1], [-274, -456, 1], [394, -2952, 5]]),
    (3313, [[3526, 2760, -1], [2287, -660, 1], [-966, 3832, 1], [105, -283, -2]]),
    (3449, [[-4568, 82, -1], [3853, -4388, -1], [-430, -1384, -1], [-62, -328, 1]]),
    (3617, [[4672, 250, -1], [-2377, 596, -1], [-358, 944, 1], [-121, -565, -2]]),
    (4217, [[-4072, -2990, -1], [-2989, -2260, -1], [-338, -664, -1], [-121, -395, -2]]),
    (4297, [[4712, -1950, -1], [2869, -1860, -1], [814, 3120, 1], [-141, -775, -2]]),
    (4441, [[4926, -1616, -1], [-4515, -5228, -1], [306, 104, -1], [-94, 696, -1]]),
    (5449, [[5682, -832, -1], [2905, -624, 1], [-338, -48, 1], [-358, -1464, -5]]),
    (7649, [[-6752, -838, -1], [3875, -2624, -1], [-598, -1832, -1], [118, 848, -1]]),
    (7753, [[4920, 4766, -1], [4341, -3772, -1], [-798, -2840, -1], [-194, -1680, -1]]),
    (8009, [[-6158, -3248, -1], [-3497, 472, -1], [-482, 1048, 1], [394, 448, 5]]),
    (8377, [[-7010, 1248, -1], [-3699, -1420, -1], [-494, -1080, -1], [205, 1209, 2]]),
    (11161, [[8206, -456, -1], [4431, 2344, 1], [-1095, 2119, -2], [666, 4528, -5]]),
    (12329, [[8632, 322, -1], [5735, -5336, -1], [-1090, 3976, 1], [-506, -1352, 5]]),
    (17713, [[8080, 6474, -1], [-8241, 9068, -1], [1347, -2371, 2], [-275, -1383, -2]]),
]


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def prime(p):
    return p >= 2 and all(p % j for j in range(2, isqrt(p)+1))


def bit(a, p):
    s = pow(a, (p-1)//2, p)
    require(s in (1, p-1), (a, p))
    return int(s != 1)


def edges(ps):
    return list(combinations([2]+ps, 2))+[(-1, p) for p in ps]


def row_bits(ps, triples):
    D = prod(ps)
    rows = dict(zip([-1, 2, 17, 89], triples))
    for d, (a, b, c) in rows.items():
        require(gcd(a, b, c) == 1 and d*a*a-b*b == (4*D//d)*c*c, (D, d))
    return {(d, p): bit(rows[d][0], p) for d, p in edges(ps) if d in rows}


def variation():
    ps = [17, 89]
    start = row_bits(ps, BASE)
    patterns = set()
    forced = []
    for l, triples in TABLE:
        require(prime(l) and l % 8 == 1 and all(bit(p, l) == 0 for p in ps), l)
        new = row_bits(ps+[l], triples)
        changes = []
        for (d, p), (a, b, c) in zip(edges(ps), AUX):
            require(b*b-d*a*a == p*c*c and gcd(a, b, c) == 1, (a, b, c))
            t = next(i for i in range(l) if (i*i-d) % l == 0)
            value = bit(b+a*t, l)
            require(value == bit(b-a*t, l) == start[d, p] ^ new[d, p], (l, d, p))
            changes.append(value)
        patterns.add(tuple(changes))
        for p in ps:
            require(new[-1, p] == new[17, 89] ^ new[p, l], (l, p))
        if [new[k] for k in edges(ps)] == [1, 0, 0, 0, 1]:
            forced.append(l)
            require(new[89, l] == 1, l)
    require(len(patterns) == 32 and len(forced) == 1, patterns)
    print('variation patterns, prescribed example:', len(patterns), forced)
    return 5*len(TABLE)


def quartic():
    a, b, c, d, e = 20, 91, 93, 172, -50
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    require((I, J) == (-3*16769, 0), (I, J))
    count = 0
    for p in (41, 409):
        require(prime(p) and bit(-50, p) == bit(2, p) == 0, p)
    for p in range(3, 501, 2):
        if not prime(p) or p in (41, 409):
            continue
        squares = {y*y % p for y in range(p)}
        soluble = False
        for x, z in [(i, 1) for i in range(p)]+[(1, 0)]:
            U, V = x*x+7*x*z-5*z*z, x*x-2*x*z+6*z*z
            R = a*x**4+b*x**3*z+c*x*x*z*z+d*x*z**3+e*z**4
            require((8*U+11*V)**2-16*R == 41*V*V, (x, z))
            require(U % p != 0 or V % p != 0, (x, z, p))
            soluble |= R % p in squares
            count += 1
        require(soluble, p)
    for y in range(256):
        if (y*y+490844) % 256 == 0:
            require((3539-4*y) % 8 == 3, y)
    require((-490844//4) % 8 == 1, '2-adic point')
    require(2*131**2-28**2 == 2*16769 and 41*14**2-80**2 == 4*409, 'conics')
    require(bit(41, 409) == bit(409, 41) == 0, 'splitting')
    require((14**2+50) % 41 == (175**2+50) % 409 == 0, 'local roots')
    entries = [bit(131, 41), bit(131, 409), int((3539 % 8) in (3, 5)),
               bit(-14, 409), bit(26-4*14, 41), bit(26-4*175, 409)]
    require(entries == [0, 0, 1, 1, 1, 0], entries)
    mat = [[0]*4 for _ in range(4)]
    for (i, j), v in zip(combinations(range(4), 2), entries):
        mat[i][j] = mat[j][i] = v
    for mask in range(1, 16):
        require(any(sum(row[j] for j in range(4) if mask >> j & 1) % 2
                    for row in mat), mask)
    print('D=16769 pairing matrix:', mat)
    return count


def isogeny():
    A = Q(45149, 4)
    B = Q(31850496)
    for t, a, b, m, n in [
        (Q(3762), -10616841, -13319381691, A, B),
        (Q(-30101, 4), -169869321, -852229595835, -2*A, A*A-4*B)
    ]:
        require(t**3+Q(5, 4)*t*t+a*t+b == 0, t)
        require(3*t+Q(5, 4) == m and 3*t*t+Q(5, 2)*t+a == n, t)
    require(A*A-4*B == Q(457, 16), B)
    # Conductor 2742 and positive sign are external inputs.
    coeff = [0, 1]
    primes = [p for p in range(2, 101) if prime(p)]
    ap = {p: p-sum((y*y+x*y-x**3-x*x+10616841*x+13319381691) % p == 0
                    for x in range(p) for y in range(p)) for p in primes}
    for n in range(2, 101):
        p = next(p for p in primes if n % p == 0)
        coeff.append(ap[p]*coeff[n//p]-(p*coeff[n//(p*p)] if 2742 % p and n % (p*p) == 0 else 0))
    x, y = Q(886, 1000), Q(888, 1000)
    lo, hi = Q(119, 1000), Q(1205, 10000)
    require(lo*lo*2742 < (2*Q(31415, 10000))**2 and
            hi*hi*2742 > (2*Q(31416, 10000))**2, 'exponent')
    require(1+lo+lo**2/2+lo**3/6 > 1/y and
            1+hi+hi**2/2+hi**3/6/(1-hi/4) < 1/x, 'exponential')
    bound = sum(c*(x if c >= 0 else y)**n/n for n, c in enumerate(coeff) if n)-2*y**101/(1-y)
    require(bound > Q(1, 2), bound)
    print('2742b lower bound on half-value, rounded:', float(bound))
    return 100


def layers():
    # Pair a lift of p-torsion against the canonical p-torsion partner
    # in a standard alternating plane of exponent p^e, for every lift.
    count = 0
    for p, limit in [(2, 5), (3, 3), (5, 2), (13, 1)]:
        for e in range(1, limit+1):
            order = p**e
            for j in range(1, e+1):
                for lift in range(order):
                    if (lift*p**(j-1)) % order == order//p:
                        require(lift % p == int(j == e), (p, j, e, lift))
                        count += 1
    return count


def check_extension31():
    counts = [variation(), quartic(), isogeny(), layers()]
    print('variation bits, quartic chart sites, series terms, lifts:', counts)
    return {'id': 'NUM-EXTENSION-031', 'kind': 'research', 'status': 'passed',
            'description': 'Conic variation, quartic local charts, rank input and pairing layers',
            'cases_checked': sum(counts)}


if __name__ == '__main__':
    print(check_extension31())
