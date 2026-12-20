"""Finite exact diagnostics for v27. Python standard library only."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import isqrt, prod


def game(n, r, full, arithmetic_model=False):
    X = (1 << n)-1
    menu = [[X] if full else [sum(1 << i for i in s)
                              for s in combinations(range(n), r-1)]]
    expected = n-1 if full else r-1
    if arithmetic_model:
        menu = [[sum(1 << (x-1) for x in range(1, n+1) if orthogonal(x, y))
                 for y in range(1, n+1)]]
        expected = 2**(r-1)-1
    for i, j in combinations(range(n), 2):
        menu.append([X ^ (1 << i), X ^ (1 << j)])

    @lru_cache(None)
    def depth(C):
        if C.bit_count() <= 1:
            return 0
        return 1+min(max(depth(C & f) for f in sensor) for sensor in menu
                     if all(C & f != C for f in sensor))

    if depth(X) != expected:
        raise AssertionError((n, r, full, depth(X)))


def slabs(n, r):
    # At prior points, certify nonemptiness up through order r-1
    # and infeasibility for every r-tuple by interpolation.
    count = 0
    M = (n+1)**(r-1)+1
    for s in combinations(range(1, n+1), r-1):
        coeff = [1]
        for x in s:
            coeff = [a-x*b for a, b in zip([0]+coeff, coeff+[0])]
        if max(map(abs, coeff)) >= M or coeff[-1] != 1:
            raise AssertionError((s, coeff))
        for x in s:
            if sum(c*x**i for i, c in enumerate(coeff)):
                raise AssertionError((s, x))
        count += 1
    for s in combinations(range(1, n+1), r):
        w = [Fraction(1, prod(x-y for y in s if x != y)) for x in s]
        if sum(map(abs, w)) >= 2*r:
            raise AssertionError(s)
        for j in range(r):
            if sum(c*x**j for c, x in zip(w, s)) != int(j == r-1):
                raise AssertionError((s, j))
        count += 1
    return count


def orthogonal(a, b):
    return (a & b).bit_count() % 2 == 0


def extremal():
    # Test all nonempty subsets of nonzero vectors in dimensions 2 through 4.
    count = 0
    for dim in range(2, 5):
        vectors = range(1, 1 << dim)
        for r in range(2, dim+1):
            kernels = {sum(1 << (x-1) for x in vectors
                           if all(orthogonal(x, y) for y in ys))
                       for ys in combinations(vectors, r-1)}
            equal = 0
            for mask in range(1, 1 << len(vectors)):
                count += 1
                hits = all(mask & k for k in kernels)
                if hits and mask.bit_count() < (1 << r)-1:
                    raise AssertionError((dim, r, mask))
                if mask.bit_count() == (1 << r)-1:
                    W = [0]+[v for v in vectors if mask & (1 << (v-1))]
                    closed = all(a ^ b in W for a in W for b in W)
                    if hits != closed:
                        raise AssertionError((dim, r, mask))
                    equal += int(hits)
            print('dimension, r, equality cases:', dim, r, equal)
    return count


def arithmetic():
    primes = (17, 89, 257, 769, 1481, 1801, 4201, 10369)
    for p in primes:
        if p % 8 != 1 or any(p % j == 0 for j in range(2, isqrt(p)+1)):
            raise AssertionError(p)
        for q in primes:
            if p != q and pow(q, (p-1)//2, p) != 1:
                raise AssertionError((p, q))
    count = 0
    for r in range(2, len(primes)+1):
        places = primes[:r]
        radicands = [prod(p for j, p in enumerate(places) if mask & (1 << j))
                     for mask in range(1, 1 << r)]
        for size in range(r+1):
            for subset in combinations(places, size):
                actual = sum(all(pow(a, (p-1)//2, p) == 1 for p in subset)
                             for a in radicands)
                if actual != 2**(r-size)-1:
                    raise AssertionError((r, subset, actual))
                count += 1
        # For odd primes outside the support, compare local square status
        # with the parity rule. Check the place 2 separately.
        for p in range(3, 300, 2):
            if p in places or any(p % j == 0 for j in range(2, isqrt(p)+1)):
                continue
            squares = {i*i % p for i in range(1, p)}
            vector = sum(1 << i for i, q in enumerate(places) if q % p not in squares)
            for mask, a in enumerate(radicands, 1):
                if (a % p in squares) != orthogonal(mask, vector) or a % 8 != 1:
                    raise AssertionError((r, p, a))
                count += 1
    return count


def check_hierarchy():
    games = geometry = 0
    for r in range(2, 9):
        n = r+2
        for full in (False, True):
            game(n, r, full)
            games += 1
        geometry += slabs(n, r)
    for r in (2, 3):
        game(2**r-1, r, False, arithmetic_model=True)
        games += 1
    bounds, local = extremal(), arithmetic()
    print('games, slab subsets, vector sets, local checks:', games, geometry, bounds, local)
    return {'id': 'NUM-HIERARCHY-027', 'kind': 'research', 'status': 'passed',
            'description': 'Exact finite games, slab interpolation, binary subspace and local square checks',
            'cases_checked': games+geometry+bounds+local}


if __name__ == '__main__':
    print(check_hierarchy())
