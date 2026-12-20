"""Exact checks for the one-step precision gap. Standard library only."""
from fractions import Fraction
from itertools import combinations
from math import comb


def menu(B):
    for a in range(1, B + 1):
        for b in range(a, B + 2 - a):
            row = [0] * B
            row[a-1] += 1
            row[b-1] += 1
            row[min(a+b, B)-1] -= 1
            yield (a, b), row


def coefficients(B, subset):
    # Carry the row operations on an identity block to recover the weights.
    n = len(subset)
    basis = {}
    for j, (_, row) in enumerate(subset):
        v = list(map(Fraction, row + [int(i == j) for i in range(n)]))
        for i in sorted(basis):
            if v[i]:
                v = [x - v[i]*y for x, y in zip(v, basis[i])]
        pivot = next((i for i in range(B) if v[i]), None)
        if pivot is not None:
            basis[pivot] = [x/v[pivot] for x in v]
    if B-1 not in basis:
        return None
    if len(basis) != n:
        raise AssertionError('Dependent spanning set at or below tested minimum')
    weights = basis[B-1][B:]
    for i in range(B):
        if sum(w*row[i] for w, (_, row) in zip(weights, subset)) != int(i == B-1):
            raise AssertionError((subset, weights))
    return weights


def check_gap():
    count = 0
    for B, m, expected in [(3, 3, [5, 5, 7, 9]), (7, 4, [15]), (8, 4, [15])]:
        pool = list(menu(B))
        factors = []
        tested = 0
        for size in range(1, m + 1):
            for subset in combinations(pool, size):
                tested += 1
                weights = coefficients(B, subset)
                if weights is None:
                    continue
                if size != m:
                    raise AssertionError((B, subset))
                factors.append(sum(map(abs, weights)))
                if B == 7 and dict(zip((p for p, _ in subset), weights)) != {
                    (1, 7): 8, (1, 1): -4, (2, 2): -2, (4, 4): -1
                }:
                    raise AssertionError(subset)
        if sorted(factors) != expected or tested != sum(
                comb(len(pool), i) for i in range(1, m+1)):
            raise AssertionError((B, factors, tested))
        print('B', B, 'subsets', tested, 'optimal-size factors', sorted(map(int, factors)))
        count += tested

    for h in range(3, 13):
        B = 2**h - 1
        pairs = [(1, B)] + [(2**i, 2**i) for i in range(h)]
        weights = [B+1] + [-2**i for i in reversed(range(h))]
        combined = {}
        for (a, b), w in zip(pairs, weights):
            for k, c in [(a, w), (b, w), (min(a+b, B), -w)]:
                combined[k] = combined.get(k, 0) + c
            # Restricted witness differs from the full witness only at B.
            def z(k):
                return 2*k-1 if k < B else 2*B+1
            if abs(z(a)+z(b)-z(min(a+b, B))) != 1:
                raise AssertionError((B, a, b))
        if {k: v for k, v in combined.items() if v} != {B: 1}:
            raise AssertionError(combined)
        if sum(map(abs, weights)) != 2*B+1:
            raise AssertionError(B)
        count += 1

    for B, chain in [(7, [1, 2, 3, 6, 7]), (15, [1, 2, 3, 6, 12, 15])]:
        pool = dict(menu(B))
        chosen = [(1, B)]
        for i, k in enumerate(chain[1:], 1):
            chosen.append(next((a, b) for a in chain[:i] for b in chain[:i]
                               if a <= b and a+b == k))
        weights = coefficients(B, [(p, pool[p]) for p in chosen])
        if weights is None or sum(map(abs, weights)) != 2*B-1:
            raise AssertionError((B, chosen))
        print('B', B, 'stable queries', len(chosen), 'factor', 2*B-1)
        count += 1
    return {'id': 'NUM-GAP-021', 'kind': 'research', 'status': 'passed',
            'description': 'Exact subset enumeration, doubling witnesses and stable chains',
            'cases_checked': count}


if __name__ == '__main__':
    print(check_gap())
