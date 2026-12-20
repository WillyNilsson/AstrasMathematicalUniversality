"""Finite exact diagnostics for v24. No external packages required."""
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
    if not 3*d*2**h < 4*B <= 4*d*2**h:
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


def partitions(items):
    if not items:
        yield ()
        return
    first, rest = items[0], items[1:]
    for p in partitions(rest):
        yield ((first,),) + p
        for j, block in enumerate(p):
            yield p[:j] + ((first,) + block,) + p[j+1:]


def partition_curve(b, x):
    n = len(b)
    curve = {}
    for p in partitions(tuple(range(n))):
        if any(sum(b[i] for i in block) for block in p):
            continue
        cost = 0
        for block in p:
            running = 0
            for i, j in zip(block, block[1:]):
                running += b[i]
                cost += abs(running)*(x[j]-x[i])
        for budget in range(n-len(p), n):
            curve[budget] = min(curve.get(budget, cost), cost)
    return curve


def forest_curve(b, x):
    # Independent enumeration via leaf elimination on chosen comparison edges.
    n = len(b)
    curve = {}
    for k in range(1, n):
        for edges in combinations(combinations(range(n), 2), k):
            adj = [set() for _ in b]
            for i, j in edges:
                adj[i].add(j)
                adj[j].add(i)
            residual = list(b)
            cost = 0
            for _ in range(k):
                i = next((i for i in range(n) if len(adj[i]) == 1), None)
                if i is None:
                    break
                j = adj[i].pop()
                adj[j].remove(i)
                cost += abs(residual[i])*abs(x[i]-x[j])
                residual[j] += residual[i]
                residual[i] = 0
            else:
                if not any(residual):
                    for budget in range(k, n):
                        curve[budget] = min(curve.get(budget, cost), cost)
    return curve


def check_partition():
    count = sum(classify(*args) for args in [
        (7, 1, 3), (10, 3, 2), (13, 2, 3), (14, 2, 3), (13, 4, 2),
        (16, 5, 2), (17, 5, 2), (13, 1, 4)])
    # At the excluded endpoint a shortest, non-doubling design exists.
    pool = list(menu(3, 1))
    if (any(spans(3, s) for s in combinations(pool, 2)) or
            not spans(3, [s for s in pool if s[1] in {(1, 3), (1, 1), (1, 2)}])):
        raise AssertionError('endpoint control')
    count += 1
    transport = 0
    for n in range(2, 6):
        x = tuple(i*i for i in range(n))
        for b in product((-2, -1, 1, 2), repeat=n):
            if sum(b):
                continue
            left, right = partition_curve(b, x), forest_curve(b, x)
            if left != right:
                raise AssertionError((b, left, right))
            transport += 1
    for N in range(2, 51):
        b = (N, 1-N, N-1, -N)
        x = (0, 1, 1+N, 2+N)
        expected = {2: N*(N+2)+(N-1)*N, 3: 3*N}
        if partition_curve(b, x) != expected or forest_curve(b, x) != expected:
            raise AssertionError(N)
        transport += 1
    print('transport curves', transport)
    return {'id': 'NUM-PARTITION-024', 'kind': 'research', 'status': 'passed',
            'description': 'Depth subsets, boundary control and exact transport curves',
            'cases_checked': count+transport}


if __name__ == '__main__':
    print(check_partition())
