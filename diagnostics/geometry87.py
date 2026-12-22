"""V87 finite tests for information, charges and the missing-coordinate example.

Integer minors and rational times are exact. Only the transcendental
functions in the last two suites use floats (absolute tolerance 1e-10).
"""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import acosh, asinh, cosh, log, sqrt
from random import Random

if __package__:
    from .line87 import det, multiply, ordp, require
else:
    from line87 import det, multiply, ordp, require


TOL = 1e-10


def minor(matrix, rows, cols):
    return det([[matrix[i][j] for j in cols] for i in rows])


def inverse(matrix):
    n = len(matrix)
    sign = det(matrix)
    require(abs(sign) == 1, ("unimodular", matrix))
    cuts = [tuple(i for i in range(n) if i != j) for j in range(n)]
    inv = [[sign * (-1)**(i+j) * minor(matrix, cuts[j], cuts[i])
            for j in range(n)] for i in range(n)]
    require(multiply(matrix, inv) == [[int(i == j) for j in range(n)]
                                     for i in range(n)], "inverse")
    return inv


def orders(matrix, p):
    """Record all nonzero minors. A missing entry has infinite valuation."""
    n = len(matrix)
    out = []
    for k in range(n+1):
        layer = {}
        for rows, cols in product(combinations(range(n), k), repeat=2):
            value = minor(matrix, rows, cols)
            if value:
                layer[rows, cols] = ordp(abs(value), p)
        require(layer, ("rank", k))
        out.append(layer)
    return out


def weights(w):
    return {i: sum(w[a] for a in i) for k in range(len(w)+1)
            for i in combinations(range(len(w)), k)}


def relative(layers, wx, wy, s, t):
    return [max(s*wx[i]+t*wy[j]-v for (i, j), v in layer.items()) for layer in layers]


def distance_sq(sums):
    vel = [v-u for u, v in zip(sums, sums[1:])]
    require(vel == sorted(vel, reverse=True), ("Smith order", sums))
    return sum(a*a for a in vel)


def probes(inv_layers, wy, t):
    """Minus the charge of each coordinate plane against the second ray."""
    out = {}
    for layer in inv_layers:
        for (j, i), v in layer.items():
            term = -t*wy[j]-v
            out[i] = max(out.get(i, term), term)
    return out


def recovered(prices, wx, total, s):
    out = [None] * (max(map(len, wx))+1)
    for i, z in prices.items():
        k = len(out)-1-len(i)
        term = total - s*wx[i] + z
        out[k] = term if out[k] is None else max(out[k], term)
    return out


def rank_five(m, j):
    c = 5**(2*m)
    a, b = 5**(2*m-j), 0
    for _ in range(j):
        a, b = -3*a-4*b, 4*a-3*b
    require(a*a+b*b == c*c and ordp(abs(a), 5) == 2*m-j, ("rotation", m, j))
    return [[c, a, b, c, 1], [1, 0, 0, 0, 0], [0, 1, 0, 0, 0],
            [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]]


def plucker_norms(matrix, cuts):
    return [sum(minor(matrix, rows, range(k))**2 for rows in combinations(range(len(matrix)), k))
            for k in cuts]


def directed(layers, w, u, reverse=False):
    """Hold u fixed. Minimize over all terms of maximal other slope."""
    weight = weights(w)
    result = 0
    for k in range(1, len(w)):
        top = sum(w[:k])
        terms = [(weight[j], weight[i], v) if reverse else (weight[i], weight[j], v)
                 for (i, j), v in layers[k].items()]
        loss = min(u*(top-x)+v for x, y, v in terms if y == top)
        result += (w[k-1]-w[k])*loss
    return result


def five_checks(large):
    count = 0
    w = (1, 0, 0, 0, -1)
    weight = weights(w)
    for m in range(1, 10 if large else 4):
        for j in range(m+1):
            matrix = rank_five(m, j)
            inv = inverse(matrix)
            c, d = 5**(2*m), 2*m-j
            require(plucker_norms(matrix, (1, 4)) == [1+c*c, 1+3*c*c], ("heights", m, j))
            steps = sorted({Q(a*m, 3) for a in range(10)} | {Q(d), Q(2*m+1, 2)})
            for p in (2, 3, 5, 7):
                layers, il = orders(matrix, p), orders(inv, p)
                for t in steps:
                    target = min(t, 2*m)+2*min(t, m) if p == 5 else 0
                    for rev in (False, True):
                        require(directed(layers, w, t, rev) == target,
                                ("directed charge", m, j, p, rev, t))
                    prices = probes(il, weight, t)
                    if p == 5:
                        require(prices[2,] == max(0, t-d), ("extra coordinate", m, j, t))
                    for s in steps:
                        sums = relative(layers, weight, weight, s, t)
                        losses = [s+t-a for a in sums[1:-1]]
                        middle = min(s, t, d)
                        expected = [min(s, 2*t, 2*m), middle, middle, min(2*s, t, 2*m)]
                        require(losses == (expected if p == 5 else [0]*4),
                                ("all intermediate minors", m, j, s, t, p))
                        require(recovered(prices, weight, 0, s) == sums,
                                ("inverse-probe recovery", m, j, s, t, p))
                        value = distance_sq(sums)
                        if p == 5 and s == t == 2*m:
                            require(value == 8*m*m+2*j*j == 8*m*m+2*prices[2,]**2,
                                    ("hidden coordinate", m, j))
                        count += 1
    return count


def block_diagonal(blocks):
    size = sum(len(b) for b in blocks)
    out = [[0]*size for _ in range(size)]
    start = 0
    for b in blocks:
        for i, row in enumerate(b):
            out[start+i][start:start+len(b)] = row
        start += len(b)
    return out


def six_checks():
    count = 0
    a = [[4, 0, -1], [3, 1, 0], [0, 1, 1]]
    eye = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    b = [[2, 1], [1, 1]]
    c = [[4, -1], [5, -1]]
    w = (1, 1, 0, 0, 0, -1)
    weight = weights(w)
    configs = [([a, eye], (0, 3, 1, 4, 5, 2), 24), ([b, b, c], (0, 2, 1, 3, 4, 5), 28)]
    for blocks, order, expected in configs:
        array = block_diagonal(blocks)
        matrix = [[array[i][j] for j in order] for i in order]
        require(plucker_norms(matrix, (2, 5)) == [25, 41], ("six heights", expected))
        require(det(matrix) == 1, ("rank-six determinant", expected))
        for p in (2, 3, 5, 7):
            layers = orders(matrix, p)
            for k in range(11):
                u = Q(k, 3)
                for rev in (False, True):
                    f = min(u, 2) + 2*min(u, 1) if p == 2 else 0
                    require(directed(layers, w, u, rev) == f, ("rank-six charge", p, u))
                    count += 1
            if p == 2:
                require(distance_sq(relative(layers, weight, weight, 2, 2)) == expected,
                        ("rank-six distance", expected))
    return count


def general_checks(large):
    rng = Random(87061)
    ncases = 0
    for n in range(2, 6):
        for _ in range(50 if large else 6):
            matrix = [[int(i == j) for i in range(n)] for j in range(n)]
            for _ in range(5*n):
                i, j = rng.sample(range(n), 2)
                v = rng.choice((-5, -2, -1, 1, 2, 5))
                matrix[i] = [x+v*y for x, y in zip(matrix[i], matrix[j])]
            inv = inverse(matrix)
            u, w = [sorted([rng.randint(-3, 3) for _ in range(n)], reverse=True) for _ in range(2)]
            wx, wy = weights(u), weights(w)
            for p in (2, 3, 5):
                layers, il = orders(matrix, p), orders(inv, p)
                for t in [Q(0), Q(2, 3), Q(5), Q(31, 4)]:
                    prices = probes(il, wy, t)
                    require(len(prices) == 2**n, "all coordinate planes")
                    s = Q(rng.randrange(26), 5)
                    sums = relative(layers, wx, wy, s, t)
                    total = s*sum(u) + t*sum(w)
                    require(sums[-1] == total, "determinant slope")
                    require(recovered(prices, wx, total, s) == sums, ("arbitrary spectra", u, w))
                    # Inversion must reverse and negate the relative coordinates.
                    reverse = relative(il, {i:-v for i, v in wy.items()},
                                       {i:-v for i, v in wx.items()}, t, s)
                    require(reverse == [z-total for z in reversed(sums)], ("inverse", sums))
                    distance_sq(sums)
                    ncases += 1
    return ncases


def tree_checks():
    count = 0
    for masses in product(range(3), repeat=5):
        if not sum(masses):
            continue
        law = [(Q(c, sum(masses)), u) for c, u in zip(masses, (0, 1, 2, 4, None))]
        for i in range(9):
            s = Q(i, 2)
            cap = [(w, s if u is None else min(s, u)) for w, u in law]
            avg = sum(w*u for w, u in cap)
            var = sum(w*(u-avg)**2 for w, u in cap)
            integral = sum(w*(2*s*u-u*u) for w, u in cap)
            diagonal = sum(w*(2*s-2*u)**2 for w, u in cap)
            for t in (s, s+Q(1, 3), s+5):
                lower = s+t-2*avg
                upper = (s+t)**2 - 2*((t-s)*2*avg+2*integral)
                direct = sum(w*(s+t-2*u)**2 for w, u in cap)
                require(upper == direct == lower**2+4*var, ("variance", s, t, law))
                later = sum(w*(2*t-2*(t if u is None else min(t, u)))**2 for w, u in law)
                r = 2*s-2*avg
                require(diagonal*later >= (r*r+2*(t-s)*r)**2, ("cross bound", s, t))
                count += 1
    return count


def carry_checks(large):
    count = 0
    for m in range(1, 41 if large else 16):
        for q in range(1, m+1):
            pairs = set()
            for rank in range(q*m):
                i, _ = divmod(rank, m)
                u, v = divmod(rank, q)
                pairs.add((u, v))
                z = q*u//m
                bit = int(i != z)
                require(i == z+bit, ("row carry", rank, m, q))
                count += 1
            require(len(pairs) == m*q, "rectangle bijection")
    return count


def entropy(values):
    counts = Counter(values)
    n = sum(counts.values())
    return sum(c/n * log(n/c) for c in counts.values())


def same_partition(x, y):
    return len(set(x)) == len(set(zip(x, y))) == len(set(y))


def information_checks(large):
    """Test the finite-classical equivalences, not the existence of an Arena."""
    count = blind = 0
    for n in range(2, 5 if large else 4):
        labels = list(product(range(2), repeat=n))
        states = list(product(range(n), repeat=2))
        for f in product(range(n), repeat=n):
            for g in labels:
                full = [(g[a], b) for a, b in states]
                shifted = [(g[a], (b+f[a]) % n) for a, b in states]
                drop = entropy(zip(f, g))-entropy(g)
                missing = entropy(zip(full, shifted))-entropy(full)
                require(abs(drop-missing) <= TOL, ("conditional entropy", n, f, g))
                require((abs(drop) <= TOL) == same_partition(full, shifted), "full test")
                for k in labels:
                    before = [(g[a], k[b]) for a, b in states]
                    after = [(g[a], k[(b+f[a]) % n]) for a, b in states]
                    same = same_partition(before, after)
                    criterion = all(
                        (k[b] == k[d]) == (k[(b+f[a]) % n] == k[(d+f[c]) % n])
                        for a, c in states if g[a] == g[c] for b, d in states)
                    require(same == criterion, ("partial test", n, f, g, k))
                    if len(set(f)) == 1 and not same:
                        # The target b - f(a) still gives exactly b up to relabeling.
                        require(same_partition([(b-f[a]) % n for a, b in states],
                                               [b for a, b in states]), "constant")
                        blind += 1
                    count += 1
    require(blind > 0, "missing constant-shift control")
    require(4*log(2) > 9*log(3)/4 + TOL, "strict three-point obstruction")
    return count, blind


def smooth_checks():
    # Integrate each profile analytically where possible, independently
    # compare the envelope to chord lengths on two concrete geometries.
    def profile(s):
        u = min(s, 1)
        return 1+u-sqrt(1+u*u)

    def integral(s):
        u = min(s, 1)
        return u+u*u/2-(u*sqrt(1+u*u)+asinh(u))/2+(s-u)*profile(1)

    count = 0
    for i in range(25):
        s = i/8
        for j in range(i, 25):
            t = j/8
            chord = sqrt(min(1,s)**2+min(1,t)**2)+max(s-1,0)+max(t-1,0)
            upper = (s+t)**2-2*(t-s)*profile(s)-4*integral(s)
            require(s+t-profile(s) <= chord+TOL and chord*chord <= upper+TOL,
                    ("triangle", s, t))
            if s == t == 1:
                require(abs(upper-(-2+2*(sqrt(2)+asinh(1)))) < TOL and
                        upper > chord*chord+TOL, "strict triangle")
            # Independently integrate the hyperbolic profile by Simpson quadrature.
            if i and i == j:
                def f(v):
                    return v-log(cosh(v))
                n = 2048
                simpson = s/(3*n)*(f(0)+f(s)+sum((2+2*(k % 2))*f(s*k/n)
                                                  for k in range(1, n)))
                actual = acosh(cosh(s)**2)**2
                estimate = 4*s*s-4*simpson
                # |f''''| <= 6, error <= 4*6*s^5/(180*n^4).
                bound = 24*s**5/(180*n**4)
                require(estimate-bound > actual+TOL and s+s-f(s) <= sqrt(actual)+TOL,
                        ("hyperbolic", s))
            count += 1
    return count


def check_geometry(verbose=False, exhaustive=False):
    information, blind = information_checks(exhaustive)
    tests = {
        "five-dimensional flags, forward and inverse minors": five_checks(exhaustive),
        "six-dimensional flag profiles": six_checks(),
        "random integral bases, arbitrary signed weights": general_checks(exhaustive),
        "tree mixtures and chord bounds": tree_checks(),
        "one-bit rectangle encodings": carry_checks(exhaustive),
        "finite translations and partition tests": information,
        "triangle and hyperbolic profiles": smooth_checks(),
    }
    if verbose:
        for name, count in tests.items():
            print(f"{count:7}  {name}")
        print("constant shifts changing the partition", blind)
    return dict(id="NUM-GEOMETRY-087", kind="research", status="passed",
                cases_checked=sum(tests.values()),
                description="V87 charge recovery, profiles and information tests")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true", help="run the extended grids")
    print(check_geometry(True, parser.parse_args().all_pairs))
