"""Finite exact diagnostics for v26. Python standard library only."""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations


def maximal(sets):
    sets = set(sets)
    return frozenset(a for a in sets if a and not any(a != b and a & b == a for b in sets))


def games(n, coarse):
    full = (1 << n)-1
    pairs = [2**i + 2**j for i, j in combinations(range(n), 2)]
    menu = [[full] if coarse else pairs]
    for i, j in combinations(range(n), 2):
        menu.append([full ^ (1 << i), full ^ (1 << j)])

    @lru_cache(None)
    def adaptive(s):
        if s.bit_count() <= 1:
            return 0
        return 1+min(max(adaptive(s & a) for a in sensor)
                     for sensor in menu if all(s & a != s for a in sensor))

    # Each pair must be separated by some selected sensor.
    masks = [sum(1 << i for i, p in enumerate(pairs)
                 if not any((p & a) == p for a in sensor)) for sensor in menu]
    if masks != [0] + [1 << i for i in range(len(pairs))]:
        raise AssertionError(masks)
    return adaptive(full), len(pairs)


def transformations():
    # Exhaust all relabelings to three symbols of a four-state sensor.
    from itertools import product
    count = 0
    for fibers in ([3, 5, 6, 9, 10, 12], [15], [7, 11, 12]):
        for labels in product(range(3), repeat=4):
            def preimage(mask):
                return sum(1 << i for i, v in enumerate(labels) if (1 << v) & mask)
            for second in product(range(4), repeat=3):
                def pull(mask):
                    return sum(1 << i for i, v in enumerate(second) if (1 << v) & mask)
                a = maximal(preimage(v) for v in maximal(pull(f) for f in fibers))
                b = maximal(sum(1 << i for i, v in enumerate(labels)
                                if (1 << second[v]) & f) for f in fibers)
                if a != b:
                    raise AssertionError((labels, second))
                count += 1
    return count


def depth_rows(B, d):
    for a in range(1, B+1):
        for b in range(a, min(B, B+d-a)+1):
            row = [0]*B
            row[a-1] += 1
            row[b-1] += 1
            row[min(B, a+b)-1] -= 1
            mask = sum(1 << i for i, x in enumerate(row[:-1]) if x)
            yield mask, (a, b), row


def representation(B, sub):
    n = len(sub)
    basis = {}
    for j, (_, _, row) in enumerate(sub):
        v = list(map(Fraction, row + [int(i == j) for i in range(n)]))
        for i in sorted(basis):
            if v[i]:
                v = [x-v[i]*y for x, y in zip(v, basis[i])]
        pivot = next((i for i in range(B) if v[i]), None)
        if pivot is None:
            return None
        basis[pivot] = [x/v[pivot] for x in v]
    if B-1 not in basis or not all(basis[B-1][B:]):
        return None
    return basis[B-1][B:]


def pattern(B, pairs):
    active = {i for a, b in pairs for i in (a, b, a+b) if i < B}
    doubles = {a for a, b in pairs if a == b}
    starts = sorted(active - {2*i for i in doubles})
    chains, ids = [], {B: (-1, 0)}
    for j, x in enumerate(starts):
        length = 0
        while True:
            ids[x] = (j, length)
            length += 1
            if x not in doubles or 2*x >= B:
                break
            x *= 2
        chains.append((length, 2*x-B if x in doubles else -1))
    other = [(ids[a], ids[b], ids[min(a+b, B)], max(0, a+b-B))
             for a, b in pairs if a != b]
    if len(chains) > 3*len(other) or set(ids) != active | {B}:
        raise AssertionError((B, pairs))
    return tuple(chains), tuple(other)


def depth():
    tested = designs = 0
    codes = {}
    for B, d, limit in [(b, 1, 5) for b in range(2, 10)] + [(6, 2, 5), (8, 3, 4)]:
        pool = list(depth_rows(B, d))
        for n in range(1, min(limit, B)+1):
            for sub in combinations(pool, n):
                tested += 1
                seen = twice = 0
                for mask, _, _ in sub:
                    twice |= seen & mask
                    seen |= mask
                if seen != twice:
                    continue
                c = representation(B, sub)
                if c is None:
                    continue
                pairs = [p for _, p, _ in sub]
                u = sum(a != b for a, b in pairs)
                norm = sum(map(abs, c))
                rhs = (4*u*2**(n-u))**2 * Fraction(13, 4)**(u-1)
                if norm**2 > rhs or sum(w*max(0, a+b-B)
                                        for w, (a, b) in zip(c, pairs)) != B:
                    raise AssertionError((B, pairs, c))
                code = pattern(B, pairs)
                if codes.setdefault(code, B) != B:
                    raise AssertionError(code)
                designs += 1
    print('depth subsets, minimal supports, distinct codes:', tested, designs, len(codes))
    return tested


def check_fibers():
    count = 0
    for n in range(3, 10):
        for coarse in (False, True):
            answer = games(n, coarse)
            if answer != (n-1 if coarse else 2, n*(n-1)//2):
                raise AssertionError((n, coarse, answer))
            count += 1
    maps = transformations()
    print('games, map pairs:', count, maps)
    return {'id': 'NUM-FIBERS-026', 'kind': 'research', 'status': 'passed',
            'description': 'Adaptive games, pullbacks and exact depth support checks',
            'cases_checked': count+maps+depth()}


if __name__ == '__main__':
    print(check_fibers())
