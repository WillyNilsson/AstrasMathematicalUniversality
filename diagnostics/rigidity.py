"""Finite exact diagnostics for v22. No external packages required."""
from fractions import Fraction
from itertools import combinations, product
from math import comb


def menu(B, d):
    for a in range(1, B+1):
        for b in range(a, min(B, B+d-a)+1):
            row = [0]*B
            row[a-1] += 1
            row[b-1] += 1
            row[min(B, a+b)-1] -= 1
            mask = sum(1 << i for i, x in enumerate(row[:-1]) if x)
            yield mask, (a, b), row


def spans(B, sub):
    pivots = {}
    for _, _, row in sub:
        v = list(map(Fraction, row))
        for i in sorted(pivots):
            if v[i]:
                v = [x-v[i]*y for x, y in zip(v, pivots[i])]
        if any(v):
            i = next(i for i, x in enumerate(v) if x)
            pivots[i] = [x/v[i] for x in v]
    return B-1 in pivots


def classify(B, d, h):
    if not 7*d*2**h < 8*B <= 8*d*2**h:
        raise AssertionError('outside window')
    pool = list(menu(B, d))
    expected = set()
    for a in range(1, d+1):
        if B <= a*2**h <= B+d:
            expected.add(frozenset([(a, B)] + [(a*2**i,)*2 for i in range(h)]))
    found = set()
    count = 0
    for n in range(1, h+2):
        for sub in combinations(pool, n):
            count += 1
            # A shortest representation cannot have a private non-target column.
            seen = twice = 0
            for mask, _, _ in sub:
                twice |= seen & mask
                seen |= mask
            if seen != twice or not spans(B, sub):
                continue
            if n < h+1:
                raise AssertionError(sub)
            found.add(frozenset(pair for _, pair, _ in sub))
    if count != sum(comb(len(pool), i) for i in range(1, h+2)) or found != expected:
        raise AssertionError((B, d, h, found, expected))
    print('B,d,h', B, d, h, 'subsets', count, 'designs', len(found))
    return count


def family(h):
    B = 15*2**h
    q = B//16
    if [a for a in range(1, 17) if B <= a*2**h <= B+16] != [15]:
        raise AssertionError(h)
    for step, length in [(15, 2**h), (16, q)]:
        # Construct a binary addition chain and combine its K rows backwards.
        chain = []
        j = 1
        for bit in bin(length)[3:]:
            chain.append((j, j))
            j *= 2
            if bit == '1':
                chain.append((j, 1))
                j += 1
        need = {B: 1}
        weights = {}
        for a, b in reversed(chain):
            a, b = a*step, b*step
            w = need.pop(a+b)
            weights[a, b] = -w
            for i in (a, b):
                need[i] = need.get(i, 0)+w
        if need != {step: length}:
            raise AssertionError(need)
        weights[step, B] = length
        residual = {}
        for (a, b), w in weights.items():
            c = min(B, a+b)
            if a+b > B+16 or abs(2*(a+b-c)-step) > step:
                raise AssertionError((h, a, b))
            for k, v in [(a, w), (b, w), (c, -w)]:
                residual[k] = residual.get(k, 0)+v
        if {k: v for k, v in residual.items() if v} != {B: 1}:
            raise AssertionError(residual)
        if sum(map(abs, weights.values())) != 2*length-1:
            raise AssertionError(weights)
    if 2*(2**h-q) != 2**(h-3):
        raise AssertionError(h)


def cycles(n):
    count = 0
    # Noise at cube vertices suffices for the convex loss of each linear rule.
    projection = tree = 0
    for errors in product((-1, 1), repeat=n):
        projection = max(projection, max(abs(n*x-sum(errors)) for x in errors))
        tree = max(tree, abs(sum(errors[:-1])))
        count += 1
    if (projection, tree) != (2*n-2, n-1):
        raise AssertionError(n)
    # Common observation for n possible true zero-sum vectors, scaled by n.
    for j in range(n):
        truth = [-2]*n
        truth[j] = 2*n-2
        if sum(truth) or max(abs(x-(n-2)) for x in truth) > n:
            raise AssertionError(truth)
        count += 1
    return count


def check_rigidity():
    count = sum(classify(*args) for args in [
        (9, 5, 1), (8, 1, 3), (11, 3, 2), (15, 2, 3), (16, 2, 3),
        (18, 5, 2), (32, 9, 2)])
    for h in range(5, 41):
        family(h)
        count += 1
    count += sum(cycles(n) for n in range(3, 13))
    return {'id': 'NUM-RIGIDITY-022', 'kind': 'research', 'status': 'passed',
            'description': 'Design subsets, binary chain identities and cycle noise checks',
            'cases_checked': count}


if __name__ == '__main__':
    print(check_rigidity())
