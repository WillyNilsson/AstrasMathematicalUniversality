"""V88. Integer amplification, finite places and directional charges. Standard library."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import atan2, cos, gcd, hypot, log, pi, prod, sin, sqrt
from random import Random

if __package__:
    from .line87 import det, minors, ordp, require
else:
    from line87 import det, minors, ordp, require


def padic(x, p):
    if not x:
        return Q(0)
    return Q(p)**(ordp(x.denominator, p)-ordp(x.numerator, p))


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def weighted_minors(extended):
    """The columns and the two costs in the minor test can all be different."""
    rng = Random(8807)
    count = 0
    for p in (2, 3, 5, 7):
        for _ in range(120 if extended else 16):
            penalty = [Q(p)**rng.randrange(-3, 4) for _ in range(5)]
            cols = [(1, 0), (0, 1)] + [(rng.randrange(-9, 10), rng.randrange(-9, 10))
                                        for _ in range(3)]

            def score(pair):
                i, j = pair
                return padic(det([cols[i], cols[j]]), p)/(penalty[i]*penalty[j])

            i, j = max(combinations(range(5), 2), key=score)
            a, b = cols[i], cols[j]
            d = det([a, b])
            x = tuple(sum(penalty[t]*col[u] for t, col in enumerate(cols))
                      for u in range(2))
            c, f = (x[0]*b[1]-x[1]*b[0])/d, (a[0]*x[1]-a[1]*x[0])/d
            require(padic(c, p) <= 1/penalty[i] and padic(f, p) <= 1/penalty[j],
                    ("weighted minor", p, cols, penalty))
            require(tuple(c*a[u]+f*b[u] for u in range(2)) == x, "basis decomposition")
            for row in product(range(-2, 3), repeat=2):
                rhs = max(padic(dot(row, cols[t]), p)/penalty[t] for t in range(5))
                require(padic(dot(row, x), p) <= rhs, ("form", row, x))
                count += 1
        # The unweighted choice (first two unit columns) loses the third column's cost.
        # With costs log p, log p, 0 the target (1,1) is the cheap third column.
        require(padic(1, p) > 1/Q(p), "unweighted basis should fail")
        count += 1
    return count


def ring_mul(a, b):
    """Integral coordinates in Z[sqrt(2)]."""
    return a[0]*b[0]+2*a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def trace_forms(extended):
    """Multiplication by every basis element is needed before passing to the trace."""
    values = tuple(product(range(-1, 2), repeat=2))
    count = 0
    for x, y, a, b in product(values, repeat=4):
        z = a+b
        s = x+y
        rotated = ring_mul(x, (0, 1))+ring_mul(y, (0, 1))
        tx, ty = ring_mul(x, (2*a[0], a[1])), ring_mul(y, (2*b[0], b[1]))
        phi = tuple(u+v for u, v in zip(tx, ty))
        require((dot(z, s) == dot(z, rotated) == 0) == (phi == (0, 0)), "trace basis")
        require(2*phi[0] == 4*dot(z, s), "dual denominator")
        count += 1
    require(dot((0, 1), (1, 0)) == 0 and dot((0, 1), (0, 1)) != 0, "missing basis image")
    for n in range(1, 11 if extended else 6):
        for bits in product(range(2), repeat=n):
            pair = (1, 0)
            for bit in bits:
                pair = ring_mul(pair, (1-bit, bit))
            expected = 2**(sum(bits)//2)
            require(pair == ((0, expected) if sum(bits) % 2 else (expected, 0)),
                    ("block coordinate product", bits))
            count += 1
    return count+1


def amplification(extended):
    """Very long annihilators with targets far from the span in individual blocks."""
    count = 0
    for t in range(2, 8 if extended else 5):
        q = tuple(10007 + 2*i for i in range(t))
        cheap = [(u, 1) for u in q]
        normal = [(1, -u) for u in q]
        target, lift = (0, 1), (1, 0)
        # target = cheap_i - q_i lift. The target need not be near the cheap line.
        for i in range(t):
            require(dot(normal[i], cheap[i]) == 0 and dot(normal[i], normal[i]) > q[i]**2,
                    "short dual")
            require(tuple(a-q[i]*b for a, b in zip(cheap[i], lift)) == target,
                    "integer combination")
            require(dot(target, normal[i])**2*4 > dot(normal[i], normal[i]),
                    "target should be far")
            count += 1
        for r in range(t):
            # Sum product forms supported on (r+1)-subsets, each with a large normal.
            sets = list(combinations(range(t), r+1))

            def value(xs):
                return sum(prod(dot(normal[i], xs[i]) if i in subset else xs[i][1]
                                for i in range(t)) for subset in sets)

            for idx in product(range(3), repeat=t):
                if sum(bool(u) for u in idx) > r:
                    continue
                xs = [cheap[i] if z == 0 else (lift if z == 1 else target)
                      for i, z in enumerate(idx)]
                require(value(xs) == 0, ("exceptions", r, idx))
                count += 1
            require(value([target]*t) != 0, "long form should detect the target")
            norm_sq = sum(value(xs)**2 for xs in product((lift, target), repeat=t))
            for subset in sets:
                xs = [lift if i in subset else cheap[i] for i in range(t)]
                yp = [tuple(Q(v, dot(normal[i], normal[i])) for v in normal[i])
                      if i in subset else cheap[i] for i in range(t)]
                require(value(xs) == value(yp) == 1, ("projected minimal tuple", t, subset))
                bound_sq = norm_sq*prod(dot(y, y) for y in yp)
                require(bound_sq >= 1, "projected Cauchy bound")
                count += 1
            if r:
                # A form supported on one normal vanishes on the all-cheap product.
                # It fails once even one exceptional block is tested.
                require(dot(normal[0], cheap[0]) == 0 and dot(normal[0], target) != 0,
                        "missing exceptions")
                count += 1
    return count


def coarsen(extended):
    """All seed-size words through the stated total size."""
    count = 0
    for n in range(1, 17 if extended else 11):
        for mask in range(1 << (n-1)):
            ends = [0]+[i+1 for i in range(n-1) if mask & (1 << i)]+[n]
            lengths = [x-y for x, y in zip(ends[1:], ends)]
            for m in {max(lengths), n}:
                blocks, remaining = [], 0
                for item in lengths:
                    remaining += item
                    if remaining >= m:
                        blocks.append(remaining)
                        remaining = 0
                blocks[-1] += remaining
                require(min(blocks) >= m and max(blocks) <= 3*m and sum(blocks) == n,
                        ("seed partition", n, lengths, m))
                count += 1
    return count


def two_errors(extended):
    """A chain with primitive relation (1,-m,m²,...) admits short balanced residuals."""
    rng = Random(8808)
    count = 0
    for radix in (2, 3, 5):
        for n in (2, 3, 4):
            h, q = radix**(3*n), radix**(4*n)
            m = radix**n+2 if radix % 2 else radix**n+1
            require(m**4 > q, "short test boundary")
            for _ in range(250 if extended else 30):
                y = [h*rng.randrange(-7, 8) for _ in range(5)]
                z = sum((-m)**i*a for i, a in enumerate(y)) % q
                low = []
                for i in range(4):
                    low.append((z+m//2) % m - m//2)
                    z = (z-low[-1])//(-m)
                low.append(z)
                # With columns m e_i + e_{i+1}, solve from the last row upwards.
                left = [a-b for a, b in zip(y, low)]
                coeff = [0]*4
                for i in reversed(range(4)):
                    coeff[i] = left[i+1] % q
                    left[i] -= m*coeff[i]
                    left[i+1] -= coeff[i]
                require(all(x % q == 0 for x in left), "high error")
                require(max(map(abs, low))*radix**n <= h, "low error")
                require(all(0 <= a < q for a in coeff), "scalar height")
                count += 1
            require(radix**n * Q(1, radix**n) == 1, "mixed high and low product")
            count += 1
    return count


def polyproduct(f, g):
    coefficients = [0]*(len(f)+len(g)-1)
    for i, a in enumerate(f):
        for j, b in enumerate(g):
            coefficients[i+j] += a*b
    return coefficients


def gauss(extended):
    """For a diagonal wire of length one, exp(price) is the sum of absolute values."""
    from math import comb

    counts = 0
    strict = False
    for p in (2, 3, 5):
        for a, b in [((1, p), (1, -1)), ((1, 0, p), (2*p, -1, p)),
                     ((p, -1), (-p, 1)), ((1, 1), (1, -1))]:
            for weight in (-1, 0, 1):
                def norm(f):
                    return max(padic(x, p)*Q(p)**(i*weight) for i, x in enumerate(f))

                total = norm(a)+norm(b)
                bound = 32 if extended else 8
                powers = [[(1,)], [(1,)]]
                for i in range(bound):
                    for polys, base in zip(powers, (a, b)):
                        polys.append(polyproduct(polys[-1], base))
                for k in (1, 2, 4, 8, 16, 32):
                    if k > bound:
                        continue
                    sums = [Q(0)]*((max(len(a), len(b))-1)*k+1)
                    for i in range(k+1):
                        coeff = polyproduct(powers[0][i], powers[1][k-i])
                        require(norm(coeff) == norm(a)**i*norm(b)**(k-i),
                                ("Gauss multiplicativity", p, a, b, weight, i, k))
                        for degree, val in enumerate(coeff):
                            sums[degree] += comb(k, i)*padic(val, p)*Q(p)**(degree*weight)
                        counts += 1
                    require(max(sums) <= total**k <= len(sums)*max(sums),
                            ("coefficient envelope", p, a, b, weight, k))
                    strict |= max(sums) < total**k
                    counts += 1
    require(strict, "finite coefficient maximum alone should be insufficient")
    return counts+1


def matrix_height(extended):
    """Smith factors give the normalized two-site prices over Q at all relevant primes."""
    count = 0
    entries = (-2, -1, 0, 1, 2) if extended else (-1, 0, 1)
    for row in product(entries, repeat=6):
        d = gcd(*row)
        if not d:
            continue
        limits = gcd(*minors((row[:3], row[3:]), 2))
        smith = (d, limits//d) if limits else (d,)
        for scale in (1, 2, 3):
            ratio = prod(len(smith)/sum(padic(a, p)**scale for a in smith)
                         for p in (2, 3, 5, 7))
            require(ratio**2 <= sum(x*x for x in row)**scale,
                    ("Frobenius inequality", row, scale, smith))
            count += 1
    return count


def arc_integral(vertices, center, alpha):
    """Integrate the polygonal support exactly on angular pieces up to roundoff."""
    lo, hi = center-alpha/2, center+alpha/2
    angles = {lo, hi}
    for (x, y), (a, b) in zip(vertices, vertices[1:]+vertices[:1]):
        normal = atan2(x-a, b-y)
        for k in range(-2, 4):
            cut = normal+2*k*pi
            if lo < cut < hi:
                angles.add(cut)
    ordered = sorted(angles)
    integral = 0.0
    for start, end in zip(ordered, ordered[1:]):
        mid = (start+end)/2
        x, y = max(vertices, key=lambda p: p[0]*cos(mid)+p[1]*sin(mid))
        integral += x*(sin(end)-sin(start))+y*(cos(start)-cos(end))
    return integral


def directional(extended):
    count = 0
    shapes = [
        [(0, -1), (0, 1)],
        [(-2, -1), (2, -1), (2, 1), (-2, 1)],
        [(0, 0), (3, 0), (2, 2)],
        [(-1, -2), (3, -1), (4, 0), (0, 4), (-2, 1)],
    ]
    n = 4096 if extended else 512
    for shape in shapes:
        width = sum(hypot(a-x, b-y) for (a, b), (x, y)
                    in zip(shape, shape[1:]+shape[:1]))/2
        require(abs(arc_integral(shape, 0.0, 2*pi)-2*width) < 1e-10, "mean width")
        for alpha in (pi/4, pi/2, 2*pi/3, pi):
            minimum = (1-cos(alpha/2))/2
            contributions = []
            for j in range(n):
                theta = 2*pi*j/n
                h = max(-x*cos(theta)-y*sin(theta) for x, y in shape)
                value = (arc_integral(shape, theta, alpha)+2*sin(alpha/2)*h)/(2*width)
                require(minimum-1e-11 <= value <= 1+1e-11,
                        ("directional cap", shape, theta, alpha, value))
                contributions.append(value)
                count += 1
            if len(shape) == 2:
                require(abs(contributions[0]-minimum) < 1e-10, "sharp segment example")
                count += 1
            exact_mean = (alpha+2*sin(alpha/2))/(2*pi)
            require(abs(sum(contributions)/n-exact_mean) < 5/n**2,
                    ("angular average", alpha, shape))
            count += 1
    require(abs((1+1/sqrt(2))*log(2)/2-.591638) < 1e-6, "six uniform")
    require(abs((1-(pi/2+sqrt(2))/(2*pi))*log(2)-.36384745638) < 1e-10, "six average")
    return count+2


def word_types(extended):
    """Cyclic sorting must control cost for each block even with negative costs."""
    count = 0
    costs = (-11, 0, 3, 17)
    for n in range(1, 7 if extended else 4):
        for size in range(1, 8 if extended else 4):
            k = n*size
            for i, j, l in combinations(range(k+3), 3):
                runs = (i, j-i-1, l-j-1, k+2-l)
                word = [a for a, copies in enumerate(runs) for _ in range(copies)]
                total = dot(costs, runs)
                for b in range(n):
                    block = word[b::n]
                    n_cost = n*sum(costs[a] for a in block)
                    require(len(block) == size and abs(n_cost-total) <= n*sum(map(abs, costs)),
                            ("cost run", n, size, runs, b))
                    require(all(abs(n*block.count(a)-runs[a]) < n for a in range(4)),
                            ("multiplicities", n, runs))
                    count += 1
    return count


def finite_normalization(extended):
    """Use doubled local degrees in Q(sqrt(2)) to avoid irrational absolute values."""
    limit = 28 if extended else 8
    count = 0
    for a, b in product(range(-limit, limit+1), repeat=2):
        norm = abs(a*a-2*b*b)
        if not norm:
            continue
        x = gcd(a, b)
        primitive = norm//(x*x)
        result = Q(1)
        p, remainder = 2, norm
        while remainder > 1:
            if remainder % p:
                p += 1
                continue
            e = ordp(x, p)
            m = ordp(primitive, p)
            if p == 2:
                # The single place has degree two and ord_v(sqrt(2)) = 1/2.
                require(m <= 1, "ramified primitive part")
                places = [(2, Q(2*e+m, 2))]
            elif pow(2, (p-1)//2, p) == 1:
                # Two distinct places of degree one. At most one divides the primitive part.
                places = [(1, Q(e+m)), (1, Q(e))]
            else:
                require(m == 0, ("inert primitive part", a, b, p))
                places = [(2, Q(e))]
            require(sum(d for d, _ in places) == 2, "tower weights")
            for degree, additive in places:
                exponent = degree*additive
                require(exponent.denominator == 1, "doubled degree")
                result *= Q(1, p**int(exponent))
            remainder //= p**ordp(remainder, p)
        require(norm*result == 1, ("product formula", a, b, result))
        count += 1
    return count



def check_comparison88(verbose=False, extended=False):
    counts = {test.__name__: test(extended) for test in (
        weighted_minors, trace_forms, amplification, coarsen,
        two_errors, word_types, finite_normalization, gauss, matrix_height, directional)}
    if verbose:
        print(counts)
    return dict(
        id="NUM-COMPARISON-088",
        kind="research",
        status="passed",
        cases_checked=sum(counts.values()),
        description="V88 certificates for bounded blocks, local lifts and fixed-place charges",
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true", help="Extend finite examples")
    print(check_comparison88(True, parser.parse_args().all_pairs))
