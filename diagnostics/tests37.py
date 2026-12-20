"""Finite exact diagnostics for v37. Standard library only."""
from functools import lru_cache
from itertools import product, combinations, combinations_with_replacement
from math import prod


def require(test, detail):
    if not test:
        raise AssertionError(detail)


def grid_count(q):
    # Corner fixed at zero. Each row uniquely forces the next row.
    count = 0
    for top in product(range(q), repeat=3):
        prev, row = None, (0,)+top
        for i in range(4):
            following = []
            for j, v in enumerate(row):
                neighbors = list(row[max(0, j-1):j])+list(row[j+1:j+2])
                if prev is not None:
                    neighbors.append(prev[j])
                following.append(((len(neighbors)+int(i < 3))*v-sum(neighbors)) % q)
            prev, row = row, following
        count += not any(row)
    return count


def determinant():
    vs = list(product(range(4), repeat=2))
    def adjacent(u, v):
        return sum(abs(a-b) for a, b in zip(u, v)) == 1
    mat = [[sum(adjacent(u, z) for z in vs) if u == v else -int(adjacent(u, v))
            for v in vs[1:]] for u in vs[1:]]
    last = 1
    for k in range(len(mat)-1):
        pivot = mat[k][k]
        for i in range(k+1, len(mat)):
            for j in range(k+1, len(mat)):
                num = pivot*mat[i][j]-mat[i][k]*mat[k][j]
                require(num % last == 0, 'Bareiss')
                mat[i][j] = num//last
        last = pivot
    return mat[-1][-1]


def parts(n, low=1):
    if n == 0:
        yield ()
    for i in range(low, n+1):
        for rest in parts(n-i, i):
            yield (i,)+rest


def value(seq, r):
    return sum(min(r, e) for e in seq)


def grid():
    order = determinant()
    require(order == 2**11*7**2, order)
    # Rank first, then minimize the largest remaining cell, breaking ties by depth.
    cells = tuple(parts(11))
    readings = {}
    while len(cells) > 1:
        def score(r):
            answers = [value(t, r) for t in cells]
            return max(answers.count(v) for v in set(answers))
        r = 1 if not readings else min(range(1, 11), key=score)
        require(2**r not in readings, 'stalled plan')
        count = grid_count(2**r)
        readings[2**r] = count
        cells = tuple(t for t in cells if 2**value(t, r) == count)
        require(cells, r)
        print('Depth and candidates remaining:', r, len(cells))
    require(tuple(readings) == (2, 16, 8), readings)
    readings[7] = grid_count(7)
    factors = []
    for p, total, depths in [(2, 11, (1, 3, 4)), (7, 2, (1,))]:
        candidates = [s for s in parts(total) if all(p**value(s, r) == readings[p**r] for r in depths)]
        require(len(candidates) == 1, candidates)
        factors.append([p**a for a in candidates[0]])
    result = [prod(col) for col in zip(*[[1]*(3-len(f))+f for f in factors])]
    require(result == [4, 112, 224], (result, readings))
    print('Grid order, counts, factors:', order, readings, result)
    return len(readings)


def plans():
    @lru_cache(None)
    def depth(group):
        if len(group) < 2:
            return 0
        options = []
        for r in range(1, 11):
            cells = {}
            for seq in group:
                cells.setdefault(value(seq, r), []).append(seq)
            if len(cells) > 1:
                options.append(1+max(depth(tuple(cell)) for cell in cells.values()))
        return min(options)
    family = tuple(parts(11))
    require(depth(family) == 4, 'adaptive depth')
    def key(seq, subset):
        return tuple(value(seq, r) for r in subset)
    target = (2, 4, 5)
    for pair in combinations(range(1, 11), 2):
        require(sum(key(s, pair) == key(target, pair) for s in family) >= 2, pair)
    for n in range(2, 21):
        group = tuple(parts(n))
        require(len({key(s, range(1, n//2+1)) for s in group}) == len(group), n)
        for r in range(1, n//2+1):
            reduced = tuple(j for j in range(1, n) if j != r)
            require(len({key(s, reduced) for s in group}) < len(group), (n, r))
    print('Grid 2-part candidate types, worst adaptive depth:', len(family), depth(family))
    return 19


def game(d, masks):
    # Exact minimax depth, one arbitrary incorrect packet.
    words = range(2**d)
    @lru_cache(None)
    def win(clean, spent, steps):
        if len(clean)+len(spent) <= 1:
            return True
        if not steps:
            return False
        for mask in masks:
            for answer in {w & mask for w in words}:
                a = tuple(w for w in clean if w & mask == answer)
                b = tuple(sorted([w for w in clean if w & mask != answer] +
                                 [w for w in spent if w & mask == answer]))
                if not win(a, b, steps-1):
                    break
            else:
                return True
        return False
    return next(i for i in range(1, 11) if win(tuple(words), (), i))


def multi(d, masks, k):
    for size in range(1, 16):
        for plan in combinations_with_replacement(masks, size):
            if all(sum((u >> j) & 1 for u in plan) >= k for j in range(d)):
                return size
    raise AssertionError('no cover')


def games():
    v36 = [sum(1 << j for j, (a, b) in enumerate([(2, 5), (4, 6), (7, 8)]) if a <= r <= b)
           for r in range(2, 9)]
    boxes = [(1, 1, 1, 2), (1, 1, 2, 3), (1, 2, 1, 1), (1, 2, 3, 3), (2, 2, 1, 3)]
    masks = [sum(1 << j for j, (a, b, c, d) in enumerate(boxes) if a <= x <= b and c <= y <= d)
             for x, y in product(range(1, 4), repeat=2)]
    for d, menu, expected in [(3, v36, (2, 4, 6, 5)), (5, masks, (3, 5, 8, 6))]:
        keep = sorted(u for u in set(menu) if not any(u != v and u & v == u for v in menu))
        result = tuple(multi(d, keep, k) for k in (1, 2, 3))+(game(d, keep),)
        require(result == expected, result)
        print('Blocks, 1/2/3-cover, adaptive one-error cost:', d, result)
    return 2


def rectangles():
    # Direct monomial multiplication from top cycles to bottom homology.
    count = 0
    for a, b, c, d, r, s in product(range(1, 5), repeat=6):
        cycles = [(x, y) for x in range(r) for y in range(s) if x+a >= r and y+c >= s]
        for i in range(min(a, b)):
            for j in range(min(c, d)):
                visible = any(x+i < min(b, r) and y+j < min(d, s) for x, y in cycles)
                if i == min(a, b)-1 and j == min(c, d)-1:
                    require(visible == (min(a, b) <= r <= max(a, b) and
                                        min(c, d) <= s <= max(c, d)), (a, b, c, d, r, s))
                if min(a, b) <= r <= max(a, b) and min(c, d) <= s <= max(c, d):
                    require(visible, (i, j))
                count += 1
    return count


def check_tests37():
    counts = [grid(), plans(), games(), rectangles()]
    print('Grid moduli, order exponents, minimax games, monomial cases:', counts)
    return dict(id='NUM-TESTS-037', kind='research', status='passed',
                description='Grid recovery, observation planning and bivariate blocks',
                cases_checked=sum(counts))


if __name__ == '__main__':
    print(check_tests37())
