"""V88. Exact weighted elimination, Gauss interpolation and label tests."""

from fractions import Fraction as Q
from itertools import product, permutations
from math import comb, prod
from random import Random

if __package__:
    from .comparison88 import dot, padic
    from .line87 import det, require
else:
    from comparison88 import dot, padic
    from line87 import det, require


def solve(p, cols, bounds, target):
    """Return expansion coefficients or an explicit separating row, never both."""
    n = len(target)
    zero = Q(0)
    if not any(target):
        return [zero]*len(cols), None
    t = next(i for i, x in enumerate(target) if x)
    score = [b*padic(col[t], p) for b, col in zip(bounds, cols, strict=True)]
    if padic(target[t], p) > max(score, default=zero):
        return None, [Q(i == t) for i in range(n)]
    k = score.index(max(score))
    pivot = cols[k]

    def project(x):
        return [a-x[t]*b/pivot[t] for a, b in zip(x, pivot, strict=True)]

    rest = [j for j in range(len(cols)) if j != k]
    c, witness = solve(p, [project(cols[j]) for j in rest],
                       [bounds[j] for j in rest], project(target))
    if witness is not None:
        witness[t] -= dot(witness, pivot)/pivot[t]
        return None, witness
    c.insert(k, zero)
    c[k] = (target[t]-sum(c[j]*cols[j][t] for j in rest))/pivot[t]
    return c, None


def elimination(extended):
    rng = Random(8811)
    count = 0
    for p in (2, 3, 5, 7):
        def rational():
            return Q(rng.randrange(-13, 14), p**rng.randrange(4))
        for _ in range(500 if extended else 40):
            d = rng.randrange(7)
            m = rng.randrange(8)
            cols = [[rational() for _ in range(d)] for _ in range(m)]
            if m > 1 and rng.randrange(3) == 0:
                cols[-1] = cols[0][:]
            seeds = [rational() if rng.randrange(5) else Q(0) for _ in cols]
            bounds = [padic(x, p)*Q(rng.randrange(9, 17), 9) for x in seeds]
            for known in (True, False):
                target = ([sum((seeds[j]*cols[j][i] for j in range(m)), Q(0))
                           for i in range(d)] if known else [rational() for _ in range(d)])
                c, row = solve(p, cols, bounds, target)
                if c is None:
                    require(not known and row is not None, "lost a known representation")
                    require(padic(dot(row, target), p) >
                            max((b*padic(dot(row, v), p)
                                 for v, b in zip(cols, bounds, strict=True)), default=0),
                            ("not separating", p, cols, bounds, target, row))
                else:
                    require(row is None and len(c) == m and
                            all(padic(c[j], p) <= bounds[j] for j in range(m)), "weights")
                    require(all(sum(c[j]*cols[j][i] for j in range(m)) == target[i]
                                for i in range(d)), ("expansion", p, target))
                count += 2
    return count


# Units of F4 are 1, a and a+1, represented by 1, 2 and 3. Here a^2 = a+1.
def multiply4(a, b):
    x = (a if b & 1 else 0) ^ (a << 1 if b & 2 else 0)
    return x ^ 7 if x & 4 else x


def determinant4(rows):
    ans = 0
    for perm in permutations(range(len(rows))):
        x = 1
        for i, j in enumerate(perm):
            x = multiply4(x, rows[i][j])
        ans ^= x   # signs agree in characteristic two
    return ans


def evaluate4(u, n):
    return [1, u, multiply4(u, u)][n % 3]


def residue(extended):
    """Extra units fix some collisions. Any one finite residue field is insufficient."""
    require(determinant4([[1, 1], [1, 1]]) == 0, "F2 collapse")
    require(determinant4([[1, 1], [1, 2]]) != 0, "F4 second unit")
    require(all(evaluate4(u, -1) == evaluate4(u, 2) for u in (1, 2, 3)), "F4 alias")
    count = 3
    for powers in product(range(-6 if extended else -2, 7 if extended else 3), repeat=3):
        mat = [[evaluate4(u, n) for n in powers] for u in (1, 2, 3)]
        require((determinant4(mat) != 0) == (len({n % 3 for n in powers}) == 3),
                ("Laurent units", powers))
        count += 1
    # In F2(Z) use unit residues Z^i. The determinant is a nonzero
    # Laurent polynomial when the exponents are distinct.
    for n in range(1, 8 if extended else 6):
        for exps in (list(range(-n, 0)), [13*(i-2) for i in range(n)],
                     [2**i for i in range(n)], [0]*n):
            terms = set()
            for perm in permutations(exps):
                terms.symmetric_difference_update([sum(i*x for i, x in enumerate(perm))])
            require(bool(terms) == (len(set(exps)) == n), ("residue interpolation", exps))
            count += 1
    return count


def visible(extended):
    cards = tuple(permutations(range(3), 2))
    w = (Q(0), Q(2, 3), Q(3, 7), Q(-8), Q(4), Q(5, 2))
    v = tuple(x*u for x, u in zip(w, [7, 9, -3, 5, -1, 3], strict=True))
    count = 0
    for n in range(1, 7 if extended else 5):
        labels = {}
        for word in product(range(6), repeat=n):
            pair = prod(w[i] for i in word), prod(v[i] for i in word)
            hist = tuple(word.count(i) for i in range(6))
            require(labels.setdefault(hist, pair) == pair, "mask must select the whole product")
            require(padic(pair[0], 2) == padic(pair[1], 2), "absolute value changed")
            count += 2
        require(len(labels) == comb(n+5, 5), "histogram count")
        count += 1
    require(len({i for i, _ in cards}) == len({j for _, j in cards}) == 3, "reports")
    # Without a full label the rule for arbitrary elementwise changes fails.
    # Over Q at v=3 all entries are units. Only the second matrix is invertible mod 3.
    require(det([[1, 1], [1, 1]]) == 0 and det([[1, 1], [1, -1]]) % 3 != 0,
            "matrix witness")
    # Relative trace control over Q(i) for the detector i.
    require((1j + (-1j)) == 0 and 1j*1j+(-1j)*(-1j) == -2, "trace multiplier")
    return count + 3


def check_gauss88(verbose=False, extended=False):
    counts = {f.__name__: f(extended) for f in (elimination, residue, visible)}
    if verbose:
        print(counts)
    return dict(id="NUM-GAUSS-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 weighted expansions and separating rows, Gauss interpolation, readable weights")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_gauss88(True, parser.parse_args().all_pairs))
