"""Exact tests of V87's first-order and weighted determinant arguments."""

from functools import lru_cache
from itertools import product, permutations, combinations
from math import gcd, prod
from random import Random

if __package__:
    from .line87 import multiply, ordp, require
else:
    from line87 import multiply, ordp, require


@lru_cache(None)
def terms(n):
    return [
        (P, (-1) ** sum(P[i] > P[j] for i, j in combinations(range(n), 2)))
        for P in permutations(range(n))
    ]


def minor(M, rows, cols):
    return sum(
        sign * prod(M[j][cols[P[i]]] for i, j in enumerate(rows)) for P, sign in terms(len(cols))
    )


def unitriangular(order, rng):
    # Both U and W=V^{-1} range freely over the unitriangular group.
    n = len(order)
    out = [[int(i == j) for j in range(n)] for i in range(n)]
    for i, j in combinations(order, 2):
        out[i][j] = rng.choice((-6, -3, -2, -1, 0, 1, 2, 3, 6))
    return out


def total(a, cols):
    return sum(a[i] for i in cols)


def derivative(M, F, G, a, d, p, check):
    n = len(F)
    q = [2 ** (2 + u - v) for u, v in zip(F, G)]
    order = sorted(range(n), key=lambda i: -q[i])
    prev_slope = score = 0
    for k in range(1, n + 1):
        choices = list(combinations(range(n), k))
        candidates = []
        for cols, rows in product(choices, repeat=2):
            c = minor(M, rows, cols)
            if c:
                candidates.append(
                    (
                        total(F, cols) - total(G, rows),
                        total(a, cols) - total(d, rows) - ordp(c, p),
                        cols,
                        rows,
                        c,
                    )
                )
        leading, slope, _, _, _ = max(candidates)
        R = tuple(sorted(order[:k]))
        require(leading == total(F, R) - total(G, R), ("leading values", M, F, G, k, candidates))
        if check and (k == n or q[order[k - 1]] != q[order[k]]):
            winners = [(cols, rows, c) for x, y, cols, rows, c in candidates if x == leading]
            require(winners == [(R, R, 1)], ("leading pivot", M, F, G, k, winners))
        score += q[order[k - 1]] * (slope - prev_slope)
        prev_slope = slope
    return score == sum(x * (y - z) for x, y, z in zip(q, a, d))


def check_derivative():
    rng = Random(87041)
    count = bad = 0
    pairs = list(product(range(3), repeat=6))
    pairs.extend(tuple(rng.randrange(3) for _ in range(8)) for _ in range(90))
    for z in pairs:
        n = len(z) // 2
        F, G = z[:n], z[n:]
        a, d = [[rng.randrange(-5, 6) for i in range(n)] for _ in range(2)]
        for reverse in (False, True):
            sign = 1 if reverse else -1
            A = sorted(range(n), key=lambda i: (-F[i], sign * G[i]))
            B = sorted(range(n), key=lambda i: (-G[i], sign * F[i]))
            M = multiply(unitriangular(B, rng), unitriangular(A, rng))
            for p in (2, 3, 5):
                ok = derivative(M, F, G, a, d, p, not reverse)
                if reverse:
                    bad += not ok
                else:
                    require(ok, ("weighted derivative", M, F, G, p))
                    count += 1
    require(bad > 0, "negative control on tie order")
    return count, bad


def masses(space, w, p):
    n = len(w)
    k = next(i for i in range(n + 1) if p**i == len(space))
    costs = [
        sum(w[i] for i in cols)
        for cols in combinations(range(n), k)
        if len({tuple(x[i] for i in cols) for x in space}) == len(space)
    ]
    return min(costs), max(costs)


def check_filtration():
    rng = Random(87042)
    count = failures = 0
    for j in range(200):
        n = 2 + j % 2
        p = 2 + j // 2 % 2
        r = range(n)
        while True:
            M = [[rng.randrange(-9, 10) for _ in r] for _ in r]
            top = minor(M, r, r)
            if top and ordp(top, p) <= 2:
                break
        # The integer matrix M induces the weight min valuation of Mx.
        # The integral of each residue dimension for positive t is a sum
        # at positive integer thresholds. Direct enumeration avoids using
        # a simultaneous splitting or any pivot-order argument.
        sub = []
        for t in range(1, ordp(top, p) + 1):
            mod = p**t
            sub.append(
                {
                    tuple(a % p for a in x)
                    for x in product(range(mod), repeat=n)
                    if all(sum(u * v for u, v in zip(row, x)) % mod == 0 for row in M)
                }
            )
        prefix = [0]
        for k in range(1, n + 1):
            dets = [minor(M, rows, range(k)) for rows in combinations(r, k)]
            prefix.append(min(ordp(a, p) for a in dets if a))
        inc = [x - y for x, y in zip(prefix[1:], prefix)]
        for w in (tuple(range(1, n + 1)), tuple(range(n, 0, -1))):
            q = sum(a * b for a, b in zip(w, inc))
            lo = sum(masses(U, w, p)[0] for U in sub)
            hi = sum(masses(U, w, p)[1] for U in sub)
            if w[0] < w[-1]:
                require(q >= hi, ("increasing", M, p, inc, q, hi))
                failures += q > hi
            else:
                require(q <= lo, ("decreasing", M, p, inc, q, lo))
                failures += q < lo
            count += 1
    require(failures > 0, "negative control for reversed inequalities")
    return count, failures


def slope_examples():
    from fractions import Fraction as R

    count = 0
    for b in range(1, 101):
        A = [[1, 0, 0], [1, b, 0], [0, 1, 1]]
        B = [[1, 0, 0], [b, 1, 0], [0, 1, 1]]
        C = [[1, 0, 0], [0, 1, 0], [0, 0, b]]
        D = [[1, 0, 0], [0, R(1, b), 0], [0, 0, R(1, b)]]
        cols = range(3)
        Y = multiply(multiply(C, A), D)
        require(Y == [[1, 0, 0], [1, 1, 0], [0, 1, 1]], ("triangular normalization", b))
        require(
            minor(B, cols, cols) == minor(Y, cols, cols) == 1 and minor(A, cols, cols) == b,
            ("pencils", b),
        )
        count += 1
    # Compare exact symbolic linear coefficients of the price in the variable
    # t=lambda log p. Integer pair (constant,linear) suffices for exp(-n t/2).
    for vc, vd in product(range(7), repeat=2):
        first = 2 * R(-vc, 2) + R(-vd, 2)
        loss = -2 * first / 3
        require(loss == R(2 * vc + vd, 3), ("unequal sum", vc, vd))
        count += 1
    return count


def pencil_poly(N, n=(1, 2), m=(2, 1), t=2):
    rows = [(i, b) for i, k in enumerate(n) for b in range(k * t)]
    cols = [(h, c) for h, k in enumerate(m) for c in range(k * t)]
    require(len(rows) == len(cols), "square")
    dp = {(0, ()): 1}
    for i, b in rows:
        nxt = {}
        for pos, (h, c) in enumerate(cols):
            options = [
                (A[i][h], (a * t * max(n) + b) * t * max(m) + c) for a, A in enumerate(N) if A[i][h]
            ]
            if not options:
                continue
            for (mask, word), v in dp.items():
                if mask & (1 << pos):
                    continue
                sign = -1 if (mask >> pos).bit_count() % 2 else 1
                for coeff, var in options:
                    key = (mask | (1 << pos), tuple(sorted(word + (var,))))
                    nxt[key] = nxt.get(key, 0) + sign * v * coeff
        dp = {k: v for k, v in nxt.items() if v}
    return {word: v for (_, word), v in dp.items()}


def content(N, n=(1, 2), m=(2, 1), t=2):
    return gcd(*pencil_poly(N, n, m, t).values())


def weight_checks():
    # Projective-line enumeration of all row/column subspaces over F_p in dimension 2.
    # Mass computed by explicit enumeration of coordinate bases.
    def spaces(p, q):
        yield (), 0
        for u in [(1, k) for k in range(p)] + [(0, 1)]:
            yield (u,), min(w for w, x in zip(q, u) if x)
        yield ((1, 0), (0, 1)), sum(q)

    def good(N, n, m, p):
        for (U, q), (V, s) in product(spaces(p, n), spaces(p, m)):
            if q + s <= sum(n):
                continue
            if all(
                sum(u[i] * A[i][h] * v[h] for i, h in product(range(2), repeat=2)) % p == 0
                for u, v, A in product(U, V, N)
            ):
                return False
        return True

    rng = Random(87043)
    count = yes = 0
    for p in (2, 3):
        data = (
            product(range(2), repeat=8)
            if p == 2
            else (tuple(rng.randrange(p) for _ in range(8)) for _ in range(80))
        )
        for z in data:
            N = ((z[0:2], z[2:4]), (z[4:6], z[6:8]))
            for n, m, t in (((1, 2), (2, 1), 2), ((1, 1), (1, 1), 1), ((0, 1), (1, 0), 1)):
                nonzero = bool(content(N, n, m, t) % p)
                require(nonzero == good(N, n, m, p), ("residue criterion", p, N, n, m, t))
                count += 1
                yes += nonzero
    require(0 < yes < count, "residue controls")
    return count, yes


def tri_checks(boundary):
    rng = Random(87044)

    def upper(n):
        return tuple(
            tuple(0 if i > j else rng.choice((-3, -1, 1, 2)) for j in range(n)) for i in range(n)
        )

    count = failures = 0
    for trial in range(36):
        if boundary:
            n = (0, 3) if trial % 3 == 0 else (1, 2)
            m = (3, 0) if trial % 3 == 1 else (1, 1, 1)
        else:
            n = (1, 2)
            m = (2, 1) if trial % 2 else (1, 1, 1)
        t = 2
        C, D = upper(len(n)), upper(len(m))
        N = [tuple(tuple(rng.randint(-1, 1) for _ in m) for _ in n) for _ in range(2)]
        base = pencil_poly(N, n, m, t)
        factor = 1
        for R, counts in ((C, n), (D, m)):
            for i, k in enumerate(counts):
                factor *= R[i][i] ** (t * k)
        expected = {word: v * factor for word, v in base.items()}
        for backwards in (False, True):
            left = tuple(zip(*C)) if backwards else C
            changed = [multiply(multiply(left, A), D) for A in N]
            exact = pencil_poly(changed, n, m, t)
            if backwards:
                failures += exact != expected
            else:
                require(exact == expected, ("polynomial transformation", N, C, D, n, m, t))
                count += 1
    require(failures > 0, "wrong triangular order")
    return count, failures


def content_examples():
    count = 0
    for c, d in product(range(1, 11), repeat=2):
        N = [((0, c), (0, 0)), ((0, 0), (d, 0))]
        require(content(N) == c * c * d**4, ("five-site unbalanced", c, d))
        require(content(N, (1, 1), (1, 1), 1) == c * d, ("five-site balanced", c, d))
        require(content(N, (0, 1), (1, 0), 1) == d, ("five-site boundary", c, d))
        count += 3
    return count


def check_derivative87(verbose=False):
    slope, ties = check_derivative()
    flag, sign = check_filtration()
    residue, nonzero = weight_checks()
    tri, rev = tri_checks(False)
    zero, backwards = tri_checks(True)
    totals = {
        "slopes from minors": slope,
        "filtrations": flag,
        "explicit slopes": slope_examples(),
        "weighted residue conditions": residue,
        "triangular determinant identities": tri,
        "triangular identities including zero masses": zero,
        "five-site contents": content_examples(),
    }
    if verbose:
        for label, amount in totals.items():
            print(f"{amount:7}  {label}")
        print("wrong tie order fails", ties, "times")
        print("wrong direction of flag comparison fails", sign, "times")
        print("nonzero residue polynomials", nonzero)
        print("reversed triangular order fails", rev, "and", backwards, "times")
    return dict(
        id="NUM-DERIVATIVE-087",
        kind="research",
        status="passed",
        cases_checked=sum(totals.values()),
        description="V87 slopes, contents, residue tests and triangular transformations",
    )


if __name__ == "__main__":
    print(check_derivative87(True))
