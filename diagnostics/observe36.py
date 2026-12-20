"""Finite exact diagnostics for v36. Standard library only."""
from itertools import product, combinations


def require(test, detail):
    if not test:
        raise AssertionError(detail)


def valuation(x, p, m):
    for i in range(m):
        if x % p:
            return i
        x //= p
    return m


def chains():
    count = 0
    for p, limit in [(2, 6), (3, 4), (5, 3)]:
        for a, b in product(range(1, limit+1), repeat=2):
            A, B = p**a, p**b
            for r in range(1, limit+2):
                n = p**r
                # Cycles in source degree one, boundaries in target degree zero.
                top = next(x for x in range(1, n+1) if A*x % n == 0)
                boundaries = {B*x % n for x in range(n)}
                for c in range(1, p**min(a, b)):
                    ext = (c*top % n) not in boundaries
                    lower, upper = c*p**max(b-a, 0), c*p**max(a-b, 0)
                    require(lower*A == B*upper, (a, b, c))
                    same = lower % n not in boundaries or upper*top % n != 0
                    v = valuation(c, p, min(a, b))
                    require(ext == (v < min(b, r)-max(0, r-a)), (a, b, r, c))
                    if v == min(a, b)-1:
                        require(ext == (min(a, b) <= r <= max(a, b)), (a, b, r))
                        require(same == (r >= min(a, b)), (a, b, r))
                    if r >= min(a, b):
                        require(same, (a, b, r, c))
                    count += 1
    return count


def covers():
    checked = 0
    # Compare greedy multicover to all multiplicities 0,1,2 at four depths.
    intervals = [(i, j) for i in range(4) for j in range(i, 4)]
    budgets = [list(product(range(k+1), repeat=4)) for k in (1, 2)]
    for size in range(1, 5):
        for family in combinations(intervals, size):
            for k, options in enumerate(budgets, 1):
                chosen = [0]*4
                for i, j in sorted(family, key=lambda x: x[1]):
                    chosen[j] += max(0, k-sum(chosen[i:j+1]))
                best = min(sum(w) for w in options if all(sum(w[i:j+1]) >= k for i, j in family))
                require(sum(chosen) == best, (family, k))
                checked += 1
    return checked


def reference_tests():
    checked = 0
    for n in (2, 3, 4, 5, 8, 9):
        def vector(i, diag, cross):
            parity = diag % 2 if n % 2 == 0 else 0
            shift = next(j for j in range(n) if (2*j+parity**2-diag) % n == 0)
            return (1, shift, 0, 0, parity) if i == 0 else (0, cross, 1, shift, parity)
        def pair(x, y, sign=1):
            return (x[0]*y[1]+sign*x[1]*y[0]+x[2]*y[3]+sign*x[3]*y[2]+x[4]*y[4]) % n
        for a, b, c in product(range(n), repeat=3):
            u = vector(0, a, 0)
            v = vector(1, c, b-u[4]*vector(1, c, 0)[4])
            require([pair(u, u), pair(u, v), pair(v, v)] == [a, b, c], (n, a, b, c))
            checked += 1
        for b in range(n):
            u, v = (1, 0, 0, 0, 0), (0, b, 1, 0, 0)
            require(pair(u, v, -1) == b and pair(v, u, -1) == -b % n, b)
            checked += 1
    return checked


def calibration():
    count = 0
    for p, m in [(2, 5), (3, 3), (5, 2), (7, 1)]:
        n = p**m
        for unknown in range(n):
            prefix, cost = 0, 0
            for j in range(m):
                for digit in range(p):
                    candidate = prefix+digit*p**j
                    if digit == p-1:
                        prefix = candidate
                        break
                    cost += 1
                    size = sum((unknown-candidate)*i % n == 0 for i in range(n))
                    if size >= p**(j+1):
                        prefix = candidate
                        break
            require(prefix == unknown and cost <= m*(p-1), (p, m, unknown))
            count += 1
        # Exact worst-case depth by minimax recurrence on small spaces.
        if n <= 32:
            from functools import lru_cache

            @lru_cache(None)
            def optimum(values):
                if len(values) <= 1:
                    return 0
                best = n
                for c in range(n):
                    parts = {}
                    for x in values:
                        parts.setdefault(valuation(x-c, p, m), []).append(x)
                    if len(parts) > 1:
                        best = min(best, 1+max(optimum(tuple(y)) for y in parts.values()))
                return best

            require(optimum(tuple(range(n))) == m*(p-1), (p, m))
    return count


def check_observe36():
    counts = [chains(), covers(), reference_tests(), calibration()]
    print('Map reductions, interval families, reference matrices, scalar recoveries:', counts)
    return dict(id='NUM-OBSERVE-036', kind='research', status='passed',
                description='Coefficient detection, multicover, fixed forms and valuation tests',
                cases_checked=sum(counts))


if __name__ == '__main__':
    print(check_observe36())
