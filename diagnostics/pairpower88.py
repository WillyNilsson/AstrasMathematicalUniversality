"""V88, the binary factor under mixing, arbitrary tail and two labels."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def mat(n, f):
    return [[f(i, j) for j in range(n)] for i in range(n)]


def plus(a, b):
    return mat(len(a), lambda i, j: a[i][j]+b[i][j])


def scale(k, a):
    return [[k*x for x in row] for row in a]


def times(a, b):
    return [[sum(x*y for x, y in zip(row, col)) for col in zip(*b)] for row in a]


def diag(n):
    return mat(n, lambda i, j: Q(int(i == j)))


def inv(a):
    n = len(a)
    x = [r[:] + s for r, s in zip(a, diag(n))]
    for j in range(n):
        k = next(i for i in range(j, n) if x[i][j])
        x[k], x[j] = x[j], x[k]
        lead = x[j][j]
        x[j] = [v/lead for v in x[j]]
        for i in range(n):
            if i != j:
                x[i] = [u-x[i][j]*v for u, v in zip(x[i], x[j])]
    y = [r[n:] for r in x]
    require(times(a, y) == diag(n), "exact inverse")
    return y


def change(c, a, d):
    return times(times(c, a), d)


def basis(rng, n, unit=False):
    a = diag(n)
    for _ in range(2*n):
        i, j = rng.sample(range(n), 2)
        q = Q(rng.randrange(-3, 4), rng.choice((1, 3) if unit else (1, 2, 3, 4)))
        a[i] = [x+q*y for x, y in zip(a[i], a[j])]
    rng.shuffle(a)
    return a


def blocks(a, b, c, d):
    return [r+s for r, s in zip(a, b)]+[r+s for r, s in zip(c, d)]


def order(x, p):
    def f(n):
        a = 0
        while n % p == 0:
            n //= p
            a += 1
        return a
    require(bool(x), "nonzero for additive order")
    return f(x.numerator)-f(x.denominator)


def entries(a):
    return [x for row in a for x in row]


def identities(rng, m, tally):
    z, e = scale(0, diag(m)), diag(m)
    c, d = (basis(rng, 2*m) for _ in range(2))
    ci, di = inv(c), inv(d)
    n = change(c, blocks(z, e, z, z), ci)
    l = change(di, blocks(z, z, e, z), d)
    p = blocks(scale(2, e), z, z, scale(6, e))
    h, k = change(c, p, ci), change(di, p, d)
    for _ in range(2):
        a, b = (mat(m, lambda i, j: Q(rng.randrange(-4, 5), rng.randrange(1, 5)))
                for _ in range(2))
        u = change(c, blocks(scale(2, a), b, b, z), d)
        w = change(c, blocks(z, a, a, scale(2, b)), d)
        x, y = times(n, w), times(w, l)
        require(plus(x, scale(3, y)) == times(h, u), "left relation")
        require(plus(scale(3, x), y) == times(u, k), "right relation")
        require(plus(scale(3, times(u, k)), scale(-1, times(h, u))) == scale(8, x),
                "eliminate the second operator")
        tally["conjugate identities"] += 1


def pivot(rng, m, tally):
    x, y = inv(basis(rng, m))[:2]
    for p in (2, 3, 5):
        a = mat(m, lambda i, j: x[i]*y[j]-x[j]*y[i])
        i, j = min(((i, j) for i in range(m) for j in range(i) if a[i][j]),
                   key=lambda z: order(a[z[0]][z[1]], p))
        b = [a[u][j]/a[i][j] for u in range(m)]
        c = [a[i][u]/a[i][j] for u in range(m)]
        require((b[i], b[j], c[i], c[j]) == (1, 0, 0, 1), "pivot block")
        require(all(order(v, p) >= 0 for v in b+c if v), "no loss of precision")
        tally["pivots"] += 1


def power(rng, n, tally):
    # W' has its two extra entries on words 0101 and 1010.
    # Enumerate its nonzero words, contract with independently mixed
    # wire frames and their inverse transposes, and compare to the target.
    cells = [(i, i, j, j, 1) for i, j in product(range(2), repeat=2)]
    cells += [(0, 1, 0, 1, 2), (1, 0, 1, 0, 2)]
    m = 2**n
    a, c = basis(rng, m, True), basis(rng, m, True)
    b, d = inv(a), inv(c)
    mixed = {}
    for word in product(cells, repeat=n):
        u, v, w, z = (sum(x[i] << j for j, x in enumerate(word)) for i in range(4))
        t = sum(x[-1] == 2 for x in word)
        require(t == (u ^ v).bit_count() == (w ^ z).bit_count(), "mismatch")
        sign = (-1)**(u.bit_count()+v.bit_count())
        two = Q((1+sign)*2**t, 2)
        require(two == int(t == 0) or (two-int(t == 0)) % 4 == 0, "two shared labels")
        tally["averaged words"] += 1
        if not t:
            continue
        for i, j, k, l in product(range(m), repeat=4):
            if a[i][u] and b[v][j] and c[k][w] and d[z][l]:
                key = i, j, k, l
                mixed[key] = mixed.get(key, 0) + 2**t*a[i][u]*b[v][j]*c[k][w]*d[z][l]
    require(min(order(v, 2) for v in mixed.values() if v) == 1, "exact unramified threshold")
    tally["mixed powers"] += 1


def check_pairpower88(verbose=False, large=False):
    rng, tally = Random(880258), Counter()
    for _ in range(96 if large else 12):
        pivot(rng, rng.randrange(2, 9), tally)
        identities(rng, rng.randrange(1, 4), tally)
    for n in range(1, 4 if large else 3):
        for _ in range(3 if large else 2):
            power(rng, n, tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-PAIR-POWER-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 binary product conjugations, valuation pivots, "
                            "mixed powers and two-label precision")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_pairpower88(True, parser.parse_args().all_pairs))
