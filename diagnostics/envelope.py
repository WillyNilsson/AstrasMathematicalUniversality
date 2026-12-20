"""Finite tests of the v23 bounds. Exact determinants, floating polynomial checks."""
from itertools import product, combinations
from math import cos, pi, sqrt


def det(matrix):
    # Fraction-free elimination with exact divisions.
    a = [list(row) for row in matrix]
    sign = previous = 1
    for i in range(len(a)-1):
        if not a[i][i]:
            j = next((j for j in range(i+1, len(a)) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign *= -1
        for j in range(i+1, len(a)):
            for k in range(i+1, len(a)):
                num = a[i][i]*a[j][k]-a[j][i]*a[i][k]
                if num % previous:
                    raise AssertionError('nonexact division')
                a[j][k] = num // previous
        previous = a[i][i]
    return sign*a[-1][-1] if a else 1


def minors(rows):
    return [(-1)**i * det(rows[:i]+rows[i+1:]) for i in range(len(rows))]


def directed():
    count = 0
    for p in (2, 3):
        for m in range(1, 6):
            pool = []
            for i, j in product(range(m), repeat=2):
                if i and j and i >= j:
                    continue
                row = tuple(p*int(i == k)-int(j == k) for k in range(1, m))
                pool.append((i, row))
            for sub in combinations(pool, m):
                r = len({i for i, _ in sub if i})
                c = minors([row for _, row in sub])
                size = sum(map(abs, c))
                if (p-1)*size > 2*p*(m-r)*p**r:
                    raise AssertionError((p, m, sub, c))
                count += 1
    return count


def depth():
    count = 0
    for B in range(2, 7):
        pool = []
        for a in range(1, B+1):
            for b in range(a, B+1):
                row = tuple(int(i == a)+int(i == b)-int(i == min(a+b, B))
                            for i in range(1, B+1))
                pool.append((row, max(1, a+b-B)))
        for m in range(1, min(5, B)+1):
            for sub in combinations(pool, m):
                rows = [row for row, _ in sub]
                d = max(d for _, d in sub)
                c = minors([row[:m-1] for row in rows])
                den = sum(x*row[-1] for x, row in zip(c, rows))
                if sum(map(abs, c)) > 2**(m+1):
                    raise AssertionError((B, sub, c))
                if den and all(sum(x*row[j] for x, row in zip(c, rows)) == 0
                               for j in range(m-1, B-1)):
                    if (2*B-d)*abs(den) > d*sum(map(abs, c)):
                        raise AssertionError((B, d, sub, c))
                count += 1
    return count


def polynomials():
    # Direct Lagrange products and derivatives, without the closed sign formula.
    tol = 1e-9
    count = 0
    for n in range(1, 25):
        nodes = [cos(j*pi/n) for j in range(n+1)]
        for t in range(41):
            x = 1-(1-sqrt(1-1/n**2))*t/40
            weights = []
            for j, node in enumerate(nodes):
                value, slope = 1.0, 0.0
                for i, other in enumerate(nodes):
                    if i != j:
                        slope = (slope*(x-other)+value)/(node-other)
                        value *= (x-other)/(node-other)
                weights.append(slope)
            norm = sum(map(abs, weights))
            if any((-1)**j*w < -tol for j, w in enumerate(weights)):
                raise AssertionError((n, x, weights))
            if norm > n*n+tol or (t == 0 and abs(norm-n*n) > tol):
                raise AssertionError((n, x, norm))
            for k in range(n+1):
                exact = k*x**(k-1) if k else 0
                estimated = sum(w*y**k for w, y in zip(weights, nodes))
                if abs(estimated-exact) > tol:
                    raise AssertionError((n, x, k))
            count += 1
    return count


def check_envelope():
    totals = [directed(), depth(), polynomials()]
    print('directed, depth, polynomial:', totals)
    return {'id': 'NUM-ENVELOPE-023', 'kind': 'research', 'status': 'passed',
            'description': 'Exact minor checks and Lagrange differentiation at absolute tolerance 1e-9',
            'cases_checked': sum(totals)}


if __name__ == '__main__':
    print(check_envelope())
