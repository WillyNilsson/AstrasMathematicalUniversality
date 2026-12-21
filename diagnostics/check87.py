"""V87 finite challenges to the proposed line and determinant comparisons."""

from fractions import Fraction as F
from itertools import product
from math import gcd
from random import Random

if __package__:
    from . import line87 as exact
else:
    import line87 as exact

require = exact.require


def pencil_checks():
    count = 0
    for b in (1, 2, 3, 4, 6, 8, 15, 25, 49, 210):
        a, c = (exact.pencil(b, switch) for switch in (False, True))
        arrays = [sorted(x[0] for row in pencil for x in row if x) for pencil in (a, c)]
        require(arrays[0] == arrays[1], ("entry multiset", b))
        for pencil, expected in ((a, b), (c, 1)):
            for axis, rank in enumerate((3, 4, 3)):
                matrix = exact.flatten(pencil, axis)
                top = tuple(exact.minors(matrix, rank))
                require(gcd(*top) == 1, ("Smith factors", b, axis))
                if axis != 1:
                    # C_R^(1/R) <= volume^(1/r) for the two ordered cuts.
                    require(expected**2 <= sum(t*t for t in top), ("volume", b, axis))
                count += 1
            for k in (1, 2, 3):
                poly = exact.blowup_polynomial(pencil, k)
                require(gcd(*poly.values()) == expected**k, ("coefficient content", b, k))
                count += 1
    alt = [[None, (1, 0), (1, 1)], [(-1, 0), None, (1, 2)], [(-1, 1), (-1, 2), None]]
    require(not exact.blowup_polynomial(alt, 1), "alternating scalar polynomial")
    poly = exact.blowup_polynomial(alt, 2)
    require(gcd(*poly.values()) == 1, "alternating content")
    blocks = [[[1, 0], [0, 1]], [[0, 1], [0, 0]], [[0, 0], [1, 0]]]
    require(exact.det(exact.evaluate_pencil(alt, blocks)) == -1, "alternating witness")
    return count+3


def scale_checks():
    # The normalized tight pencil has one slice per column label, represented
    # here as the maps out of row coordinates, including the boundary tie.
    count = 0
    for z in (F(1), F(4, 5), F(2, 3), F(1, 2), F(1, 3), F(1, 16)):
        t = max(z, F(1, 2))
        left, right = (1, 1, 1/t), (1, t, t)
        values = (left[0]*right[0], left[1]*right[0], left[1]*right[1],
                  left[2]*right[1], left[2]*right[2])
        targets = (1, 1, z, 1, 1)
        require(all(a >= b for a, b in zip(values, targets)), ("wire coverage", z))
        support = [a == b for a, b in zip(values, targets)]
        matrices = (1, (int(support[1])+2*support[2]) << 3, 2 << 6, 4 << 6)
        table = exact.relation(matrices, 3)
        w, v = (t.numerator, t.numerator, t.denominator), (t.denominator, t.numerator, t.numerator)
        require(exact.expands(table, w, v), ("residue subspaces", z))
        # Search independently for a cheaper diagonal split. The row weights
        # are minimized exactly for each rational pair of relative column costs.
        expected = 8 if z <= F(1, 2) else 4+4*z+1/z
        grid = {F(i, j) for i in range(1, 9) for j in range(1, 9)}
        candidates = [(1+max(1, z/u)+max(1/u, 1/v))*(1+u+v)
                      for u, v in product(grid, repeat=2)]
        require(min(candidates) == sum(left)*sum(right) == expected, ("scale", z))
        count += len(table)+len(candidates)
    return count


def tensor_checks(exhaustive=False):
    """Check all subspaces of the product input, without using the exchange lemma."""
    choices = ((1, 1), (2, 1), (1, 2))
    tables = []
    for mat_space in exact.binary_spaces(4):
        matrices = exact.binary_basis(mat_space)
        table = exact.relation(matrices, 2)
        flags = [(w, z) for w, z in product(choices, repeat=2) if exact.expands(table, w, z)]
        if flags:
            tables.append((matrices, flags))
    require(len(exact.binary_spaces(4)) == 67, "subspace enumeration")
    if exhaustive:
        pairs = product(tables, repeat=2)
    else:
        rng = Random(87)
        pairs = [(t, rng.choice(tables)) for t in tables]
    count = 0
    for (a, af), (b, bf) in pairs:
        tensor = [exact.kron_binary(i, j) for i, j in product(a, b)]
        table = exact.relation(tensor, 4)
        for (u, v), (w, z) in product(af, bf):
            left = tuple(x*y for x, y in product(u, w))
            right = tuple(x*y for x, y in product(v, z))
            require(exact.expands(table, left, right), ("tensorization", a, b, u, v, w, z))
            count += 1  # one test includes all 67 product input subspaces
    return count


def flag_checks(rounds=160):
    rng = Random(8701)
    count = reversed_failures = 0

    def invertible(n):
        while True:
            a = [[rng.randrange(-5, 6) for _ in range(n)] for _ in range(n)]
            if exact.det(a):
                return a

    for j in range(rounds):
        n = 2+j % 3
        f, g = invertible(n), invertible(n)
        x, y = [[rng.randrange(4) for _ in range(n)] for _ in range(2)]
        if j == 0:
            f = g = [[1, 1], [0, 2]]
            x, y = [1, 0], [0, 1]
        a = sorted(range(n), key=lambda i: (-x[i], -y[i]))
        b = sorted(range(n), key=lambda i: (-y[i], -x[i]))
        q = [2**(3+x[i]-y[i]) for i in range(n)]  # common denominator cancels
        for p in (2, 3, 5):
            orders = exact.relative_orders(f, g, p)
            require(orders == sorted(orders), ("Smith order", f, g, p))
            bound = sum(u*v for u, v in zip(sorted(q, reverse=True), orders))

            def value(order_g, order_f):
                dg, df = exact.increments(g, order_g, p), exact.increments(f, order_f, p)
                return sum(q[i]*(dg[i]-df[i]) for i in range(n))

            require(value(b, a) >= bound, ("relative flags", f, g, p, a, b, q))
            reversed_failures += value(a, b) < bound
            count += 1
    require(reversed_failures > 0, "wrong-order negative control")
    return count, reversed_failures


def chain_checks(rounds=60):
    """Full determinant products with multiple bonds and off-path perturbations.

    Each slot on an edge has a price. Exactly D combined indices have
    nonpositive valuation. On each consecutive selected block we plant a
    permutation modulo p. All other entries vary independently.
    """
    rng = Random(8702)
    count = 0
    patterns = [(2, 1, 1), (4, 2, 1, 1), (2, 2, 2, 1, 1), (4, 1, 1, 1, 1)]
    for j in range(rounds):
        p = (2, 3, 5, 7)[j % 4]
        edges = [rng.choice(patterns[1:]) for _ in range(2+j % 4)]
        if j % 4 == 0:
            edges = [patterns[0]]*3
        d = sum(edges[0])
        y = [[int(i == k) for k in range(d)] for i in range(d)]
        selected = list(range(d))
        expected = 0
        for multiplicities in edges+[None]:
            if multiplicities is None:
                next_selected, weights = list(range(d)), [0]*d
            else:
                w = [(d//s).bit_length()-1 for s in multiplicities]
                slots = range(1, 1+max(multiplicities))
                threshold = [max(u for u, r in zip(w, multiplicities) if r >= slot)
                             for slot in slots]
                weights = [u-c for u in w for c in threshold]
                next_selected = [i for i, z in enumerate(weights) if z <= 0]
                require(len(next_selected) == d, "selected size")
            rng.shuffle(next_selected)
            # Unselected blocks deliberately contain arbitrary units.
            site = [[rng.randrange(-8, 9) for _ in weights] for _ in y[0]]
            for i, row in enumerate(selected):
                for k, col in enumerate(next_selected):
                    site[row][col] = p*rng.randrange(-3, 4)+int(i == k)
            y = exact.multiply(y, site)
            # Clear the negative powers by one common shift.
            shift = -min(weights)
            y = [[entry*p**(v+shift) for entry, v in zip(row, weights)] for row in y]
            expected += sum(weights[i]+shift for i in next_selected)
            selected = next_selected
        require(exact.ordp(exact.det(y), p) == expected, ("unique leading term", j, p))
        count += 1
    # Two equal-cost routes, opposite coefficients. Cardinality one cannot
    # select a unique cheapest term when the tied weights are split.
    require(exact.multiply([[1, 1]], [[1], [-1]]) == [[0]], "tied path")
    return count+1



def lattice_checks():
    """A two-dimensional Gram calculation with different lifts at 2 and 3."""
    count = 0
    strict = corrections_needed = 0
    for a, b, d, z in product(range(1, 6), range(1, 5), (1, 2, 3, 6, 9), (1, 2, 3)):
        # y = (a,b)/d, auxiliary vector (z,1), common scalar gamma=1.
        if a == b*z:
            continue
        cov_y = F(a*a+b*b, d*d)
        cov_z = z*z+1
        bonus, volume_cost, index_sq = 1, 1, 1
        for p in (2, 3):
            # The twist at p has determinant p. Allow a non-diagonal matrix.
            lift = [[p, 1], [0, 1]] if p == 2 else [[1, 0], [1, p]]
            cleared = exact.multiply(lift, [[a, z], [b, 1]])
            gram = exact.multiply(exact.transpose(cleared), cleared)
            bonus *= p**exact.ordp(exact.det(gram), p)
            index_sq *= p**(2*exact.ordp(d, p))
            volume_cost *= p**(2*exact.ordp(exact.det(lift), p))
        budget = cov_y*cov_z*index_sq*volume_cost
        require(bonus <= budget, ("Gram residual", a, b, d, z))
        strict += bonus > 1
        corrections_needed += bonus > budget/index_sq
        count += 1
    require(strict and corrections_needed, "residual or clearing control inactive")
    return count, corrections_needed


def polynomial_checks():
    add, mul, diff = exact.poly_add, exact.poly_mul, exact.derivative
    count, sharp = 0, 0
    # Characteristic zero. Coefficients in {-1,0,1}, degrees through two.
    polys = {exact.poly_trim(x) for x in product(range(-1, 2), repeat=3)}
    polys.discard(())
    for f, g in product(polys, repeat=2):
        h = add(f, g)
        if not h or max(len(f), len(g)) == 1 or len(exact.poly_gcd(f, g)) > 1:
            continue
        total = mul(mul(f, g), h)
        repeated = exact.poly_gcd(total, diff(total))
        distinct = len(total)-len(repeated)
        wr = add(mul(diff(f), g), mul(f, diff(g)), -1)
        require(wr and exact.poly_gcd(wr, repeated) == repeated, ("Wronskian", f, g))
        d = max(map(len, (f, g, h)))-1
        require(d < distinct, ("Mason", f, g))
        sharp += d == distinct-1
        count += 1
    require(0 < sharp < count, "degenerate polynomial suite")
    for p in (2, 3, 5, 7):
        fp = (0,)*p+(1,)
        gp = add((1,), fp, -1)
        require(all(c % p == 0 for c in diff(fp)+diff(gp)), "positive characteristic")
        count += 1
    for m in range(2, 33):
        x, xm = (0, 1), (0,)*m+(1,)
        f = [[x, add(add(mul(x, xm), mul(x, x), -1), xm, -1)], [(1,), add(xm, x, -1)]]
        g = [[add((int(i == j),), f[i][j], -1) for j in range(2)] for i in range(2)]
        df = [[diff(v) for v in row] for row in f]
        require(exact.poly_det(f) == xm and exact.poly_det(g) == (1,), ("matrix roots", m))
        require(exact.poly_det(df) == add(diff(xm), (1,), -1), ("matrix differential", m))
        count += 1
    return count, sharp


def unequal_checks():
    # Direct sum of two disjoint wires of dimensions u^2 and v^2,
    # one on each unit interval. The weights on their two blocks are
    # u/(u+v) and v/(u+v). All comparisons are exponentiated and exact.
    count = 0
    for u, v, a, b in product((1, 2, 3), (1, 2, 3), range(1, 7), range(1, 7)):
        n = u+v
        # The singular values of the first cut are a repeated u^2 times,
        # and bv once. At the second cut the roles are reversed.
        for r, s, c, d in ((u, v, a, b), (v, u, b, a)):
            weights = sorted([1]*(r*r)+[r*s], reverse=True)
            sigma = sorted([c]*(r*r)+[s*d], reverse=True)
            degree = 1
            for w, x in zip(weights, sigma):
                degree *= x**w
            require((a**u*b**v)**r <= degree, ("cut", u, v, a, b))
            # exp(weighted log sigma) <= norm * exp(-entropy/2)
            norm_sq = u*u*a*a+v*v*b*b
            require(degree**2*(n*r)**(n*r) <= norm_sq**(n*r)*(r*s)**(r*s),
                    ("entropy correction", u, v, a, b))
        # At lambda=4 and width 2 each ratio below is the exponential of
        # twice the normalized loss, (u+v)/(u/p^(2*ord_p a)+v/p^(2*ord_p b)).
        finite = F(1)
        for p in (2, 3, 5):
            finite *= n/(F(u, p**(2*exact.ordp(a, p))) + F(v, p**(2*exact.ordp(b, p))))
        require(finite**n <= a**(2*u)*b**(2*v), ("finite vs tangent", u, v, a, b))
        count += 1
    return count


def check87(verbose=False, exhaustive=False):
    flags, wrong = flag_checks(1600 if exhaustive else 160)
    gram, clearing = lattice_checks()
    polys, sharp = polynomial_checks()
    tests = {
        "flattenings and block determinants": pencil_checks(),
        "subspaces and finite weight grid": scale_checks(),
        "tensor products, all 67 binary input subspaces per pair": tensor_checks(exhaustive),
        "relative flag inequalities": flags,
        "endpoint determinants and tied control": chain_checks(600 if exhaustive else 60),
        "cleared Gram matrices": gram,
        "polynomial and matrix tests": polys,
        "unequal direct sum cases": unequal_checks(),
    }
    if verbose:
        for name, count in tests.items():
            print(f"{count:7}  {name}")
        print("wrong flag order fails", wrong, "times")
        print("omitting the index fails", clearing, "times")
        print("sharp scalar polynomial examples", sharp)
    return dict(id="NUM-LINE-087", kind="research", status="passed",
                cases_checked=sum(tests.values()),
                description="V87 determinant, residue, weighted flag and polynomial diagnostics")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true", help="exhaust the finite binary pair suite")
    print(check87(True, parser.parse_args().all_pairs))
