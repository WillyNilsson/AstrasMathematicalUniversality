"""Finite exact diagnostics for v28. Only the Python standard library is needed."""
from collections import Counter
from itertools import combinations
from math import comb, isqrt, prod


def rank(columns):
    pivots = {}
    for value in columns:
        while value:
            i = value.bit_length()-1
            if i not in pivots:
                pivots[i] = value
                break
            value ^= pivots[i]
    return len(pivots)


def submasks(mask):
    original = mask
    while mask:
        yield mask
        mask = (mask-1) & original
    yield 0


def complex_faces(facets):
    return {f for facet in facets for f in submasks(facet)}


def reduced(faces):
    # Augmented boundary matrices over F2. Homology and cohomology
    # have equal dimensions over a field. Keys are degrees, including -1.
    levels = {}
    for face in faces:
        levels.setdefault(face.bit_count(), []).append(face)
    ranks = Counter()
    for size, level in levels.items():
        if size == 0:
            continue
        indices = {f: i for i, f in enumerate(levels[size-1])}
        cols = []
        for face in level:
            bits = face
            col = 0
            while bits:
                low = bits & -bits
                col ^= 1 << indices[face ^ low]
                bits ^= low
            cols.append(col)
        ranks[size] = rank(cols)
    return {s-1: len(level)-ranks[s]-ranks[s+1] for s, level in levels.items()
            if len(level) != ranks[s]+ranks[s+1]}


def verify(n, facets):
    faces = complex_faces(facets)
    e = [0]*(n+1)
    for w in range(1 << n):
        induced = {s for s in submasks(w) if s in faces}
        betti = reduced(induced)
        j = w.bit_count()
        e[j] += sum((-1)**(i+1)*v for i, v in betti.items())
        if j >= 2:
            minimal = w not in faces and all((w ^ (1 << i)) in faces
                                              for i in range(n) if w >> i & 1)
            if minimal != bool(betti.get(j-2)):
                raise AssertionError((w, betti))
    recovered = [sum((-1)**k*comb(n-k, j-k)*e[k] for k in range(j+1))
                 for j in range(n+1)]
    direct = Counter(f.bit_count() for f in faces)
    if recovered != [direct[j] for j in range(n+1)]:
        raise AssertionError((facets, recovered, direct))
    return max(j for j, v in enumerate(recovered) if v)


def topology():
    count = 0
    # Enumerate labeled simplicial complexes containing all four vertices.
    base = {0, 1, 2, 4, 8}
    extra = sorted(set(range(16))-base)
    models = 0
    for flags in range(1 << len(extra)):
        faces = base | {s for j, s in enumerate(extra) if flags >> j & 1}
        if complex_faces(faces) != faces:
            continue
        if verify(4, faces) != max(s.bit_count() for s in faces):
            raise AssertionError(faces)
        count += 16
        models += 1
    if models != 114:
        raise AssertionError(models)
    for n in range(3, 10):
        for facets, expected in [([1 | (1 << j) for j in range(1, n)], 2),
                                 ([(1 << (n-1))-1, 1 | (1 << (n-1))], n-1)]:
            if reduced(complex_faces(facets)) or verify(n, facets) != expected:
                raise AssertionError((n, facets))
            count += 1 << n
        for r in range(2, n+1):
            facets = [sum(1 << j for j in s) for s in combinations(range(n), r-1)]
            if reduced(complex_faces(facets)) != {r-2: comb(n-1, r-1)}:
                raise AssertionError((n, r))
            count += 1
    for r in range(2, 5):
        n = (1 << r)-1
        facets = [sum(1 << (j-1) for j in range(1, n+1) if not (j & a).bit_count() % 2)
                  for a in range(1, n+1)]
        betti = reduced(complex_faces(facets))
        if betti != {r-2: 2**comb(r, 2)}:
            raise AssertionError(betti)
        print('binary dimension', r, 'reduced Betti', betti)
        count += 1
    return count


def prime(n):
    return n >= 2 and all(n % k for k in range(2, isqrt(n)+1))


def arithmetic():
    count = 0
    family = [p for p in range(17, 1001, 8) if prime(p) and pow(2, (p-1)//4, p) == p-1]
    if len(family) != 23 or family[:2] != [17, 41]:
        raise AssertionError(family)
    for p in family:
        y = 0 if p % 16 == 1 else 2
        if not any((x**4-p-2*y*y) % 32 == 0 for x in (1, 3)):
            raise AssertionError(('2', p))
        count += 1
        residues = {x*x % p for x in range(1, p)}
        roots = [a for a in range(p) if 2*a*a % p == 1]
        if len(roots) != 2 or any(a in residues for a in roots):
            raise AssertionError(('bad prime', p))
        count += 1
        for l in range(3, 501, 2):
            if l == p or not prime(l):
                continue
            ys = Counter(2*y*y % l for y in range(l))
            points = sum(ys[(x**4-p) % l] for x in range(l)) + ys[1]
            if not points or (points-l-1)**2 > 4*l:
                raise AssertionError((p, l, points))
            if pow(p, (l-1)//2, l) == 1 and l % p not in residues:
                raise AssertionError(('reciprocity', p, l))
            count += 1
    if 5**4-2*16**2 != 113 or pow(2, 28, 113) != 1:
        raise AssertionError('rational control')
    print('primes in family through 1000:', len(family))
    return count+1


def composite():
    count = 0
    for r in range(2, 10):
        factors = [17, 41, 97, 137, 193, 241, 313, 401, 409][:r]
        if r % 2 == 0:
            factors[-1] = 113
        D = prod(factors)
        forced = 0
        for i, p in enumerate(factors):
            if not prime(p) or p % 8 != 1:
                raise AssertionError(p)
            a = next(a for a in range(p) if (2*a*a-1) % p == 0)
            if pow(a, (p-1)//2, p) != 1:
                forced |= 1 << i
        full = (1 << r)-1
        allowed = [x for x in range(full+1) if x.bit_count() % 2 == 0]
        if forced in allowed:
            raise AssertionError(D)
        facets = [full ^ (x ^ forced) for x in allowed]
        faces = complex_faces(facets)
        if reduced(faces) != {r-2: 1}:
            raise AssertionError(D)
        for mask in range(full+1):
            if (mask in faces) != (mask != full):
                raise AssertionError((D, mask))
            count += 1
        y = 0 if D % 16 == 1 else 2
        if not any((x**4-D-2*y*y) % 32 == 0 for x in (1, 3)):
            raise AssertionError(D)
        count += 1
        for l in range(3, 300, 2):
            if not prime(l) or D % l == 0:
                continue
            ys = Counter(2*y*y % l for y in range(l))
            points = sum(ys[(x**4-D) % l] for x in range(l)) + ys[1]
            signs = prod(1 if pow(l, (p-1)//2, p) == 1 else -1 for p in factors)
            if not points or (points-l-1)**2 > 4*l or signs % l != pow(D, (l-1)//2, l):
                raise AssertionError((D, l))
            count += 1
    return count


def check_cohomology():
    a, b = topology(), arithmetic()+composite()
    print('topological checks, local arithmetic checks:', a, b)
    return {'id': 'NUM-COHOMOLOGY-028', 'kind': 'research', 'status': 'passed',
            'description': 'Exact reduced cohomology ranks, face inversion and finite local arithmetic',
            'cases_checked': a+b}


if __name__ == '__main__':
    print(check_cohomology())
