"""V88 reversible stabilizer conversion and loss test. Exact modular arithmetic."""

from collections import Counter
from itertools import product, combinations
from math import gcd, isqrt, lcm, prod
from random import Random

if __package__:
    from .line87 import require
    from .ports88 import generated, group
else:
    from line87 import require
    from ports88 import generated, group


def four(d):
    # Enumerate sums of two squares twice. No prime test on d.
    seen = {a*a+b*b: (a, b) for a in range(isqrt(d)+1) for b in range(isqrt(d-a*a)+1)}
    for t, ab in seen.items():
        if d-t in seen:
            return ab + seen[d-t]
    raise AssertionError("four squares")


def frame(m, binary=False):
    """Integer columns. The transformed order is s, w+v, Aw."""
    if binary:
        require(m == 2, "three-copy shortcut is binary")
        a = ((1,),)
    else:
        x, y, z, t = four(m-1)
        a = ((x, -y, -z, -t), (y, x, -t, z), (z, t, x, -y), (t, -z, y, x))
    r = len(a)
    out = []
    for j in range(2*r+1):
        col = [int(i == j) for i in range(2*r+1)]
        h, u, v = col[0], col[1:r+1], col[r+1:]
        w = [u[i]-sum(v[:i+1])-h for i in range(r)]
        out.append(tuple([h+sum(v)] + [w[i]+v[i] for i in range(r)] +
                         [sum(b*c for b, c in zip(row, w)) for row in a]))
    for i, u in enumerate(out):
        for j, v in enumerate(out):
            want = int(i == j == 0 or (i*j != 0 and abs(i-j) == r))
            require((sum(b*c for b, c in zip(u, v))-want) % m == 0, "bilinear Gram identity")
    return out


def convert(shape, columns, values):
    return tuple(tuple(sum(w[j]*c for w, c in zip(values, row)) % d
                       for j, d in enumerate(shape)) for row in zip(*columns))


def add(shape, u, v):
    return tuple((x+y) % d for x, y, d in zip(u, v, shape))


def phases(shape, rng):
    n = 2*lcm(*shape)
    coef = [rng.randrange(n)*n//(2*d) * (1 if d % 2 == 0 else 2) for d in shape]
    linear = [rng.randrange(d)*(n//d) for d in shape]
    cross = [(i, j, rng.randrange(n)*(n//gcd(shape[i], shape[j])))
             for i, j in combinations(range(len(shape)), 2)]

    def phase(x):
        return (sum(c*y*y+b*y for c, b, y in zip(coef, linear, x)) +
                sum(c*x[i]*x[j] for i, j, c in cross)) % n

    return n, phase


def correction(shape, cols, f, u):
    r = len(cols)//2
    z = sum(f(w) for w in convert(shape, cols, u)) - f(u[0])
    for i in range(1, r+1):
        z -= f(add(shape, u[i], u[i+r])) - f(u[i]) - f(u[i+r])
    return z


def check_frames(full, rng):
    tally = Counter()
    for m in range(1, 1025 if full else 66):
        frame(m)
        tally["frame"] += 1
    for shape in [(2,), (2, 4), (3, 5), (4, 4, 2), (8, 9), (6, 12, 5)]:
        cols = frame(lcm(*shape))
        for _ in range(250 if full else 10):
            n, f = phases(shape, rng)
            u, v = (tuple(tuple(rng.randrange(d) for d in shape) for _ in cols) for _ in range(2))
            w = tuple(add(shape, a, b) for a, b in zip(u, v))
            val = lambda x: correction(shape, cols, f, x)
            require((val(w)-val(u)-val(v)) % n == 0, "residual character")
            tally["character"] += 1
    return tally


def rank(rows, p):
    """Row reduction over the prime field. No floating point tolerance."""
    base = {}
    for key in sorted({i for i, _ in rows}):
        row = {j: val for (i, j), val in rows.items() if i == key and val % p}
        while row:
            j = min(row)
            c = row[j]
            if j not in base:
                inv = pow(c, -1, p)
                base[j] = {k: v*inv % p for k, v in row.items()}
                break
            for k, v in base[j].items():
                row[k] = (row.get(k, 0) - c*v) % p
                if not row[k]:
                    del row[k]
    return len(base)


def split(w, cut):
    return tuple(x for j, x in enumerate(w) if cut >> j & 1)


def cut_rank(words, cut):
    return rank({(split(w, cut), split(w, ~cut)): v for w, v in words.items()}, 241)


def test_code(shape, code, phase, n):
    """Use a field where all the required roots stay distinct."""
    p = 241
    require(all(p % k for k in range(2, isqrt(p)+1)), "prime field")
    require((p-1) % n == 0, "all phase orders divide the group order")
    root = next(r for r in range(1, p) if pow(r, n, p) == 1 and
                all(pow(r, j, p) != 1 for j in range(1, n)))
    value = [pow(root, k, p) for k in range(n)]
    chars = group(shape)
    b = {(x, y): (phase(add(shape, x, y))-phase(x)-phase(y)) % n for x in code for y in code}
    table = {(v, y): sum(a*c*(n//d) for a, c, d in zip(v, y, shape)) % n
             for v in chars for y in code}
    out = {}
    tally = Counter()
    for x in code:
        for v in chars:
            a = sum(value[(b[x, y]-table[v, y]) % n] for y in code) % p
            support = all(b[x, y] == table[v, y] for y in code)
            require(a == (len(code) if support else 0), "unsigned Fourier support and constant")
            if a:
                out[tuple(zip(x, v))] = 1
            tally["coefficient"] += 1
    require(len(out) == prod(shape), "code size")
    for cut in range(1, 1 << (len(shape)-1)):
        ordinary = cut_rank(dict.fromkeys(code, 1), cut)
        phased = cut_rank({x: value[phase(x) % n] for x in code}, cut)
        lifted = cut_rank(out, cut)
        a = [x for x in code if not any(split(x, ~cut))]
        c = [x for x in code if not any(split(x, cut))]
        factor = len({tuple(b[x, y] for y in c) for x in a})
        require(phased == ordinary*factor, "rank of each translated character block")
        require(lifted == phased**2, "squared rank across the original parties")
        tally["cut"] += 1
    return tally


def three_qubits(full):
    """Evaluate every coefficient after undoing the local phase on the converted words."""
    tally = Counter()
    shape = (2,)*3
    c = group(shape)
    zero = (0,)*3
    cols = frame(2, True)
    vals = [1, 4, 16, 13]  # 4 has order four modulo 17
    forms = range(8 if full else 2)
    for mask in forms:
        def f(x):
            return (sum(x) + sum(2*x[i]*x[j] for k, (i, j) in enumerate(combinations(range(3), 2))
                                 if mask >> k & 1)) % 4
        singles = {x: 0 for x in product((0, 1), repeat=3)}
        # One unary correction per site, evaluated on the basis words.
        for x in singles:
            words = [tuple(x[i] if j == 0 else 0 for j in range(3)) for i in range(3)]
            singles[x] = correction(shape, cols, lambda a: a[0], words)
        mapped = {}
        for z, x, y in product(c, repeat=3):
            words = convert(shape, cols, (z, x, y))
            tilt = sum(singles[v] for v in zip(z, x, y))
            mapped[z, x, y] = vals[(sum(f(w) for w in words)-tilt) % 4]
        for z, x, v in product(c, repeat=3):
            result = sum(mapped[z, x, y]*(-1)**sum(a*b for a, b in zip(v, y)) for y in c)
            ok = all((f(add(shape, x, y))-f(x)-f(y)-2*sum(a*b for a, b in zip(v, y))) % 4 == 0
                     for y in c)
            require((result - (8*vals[f(z)] if ok else 0)) % 17 == 0, "local three-copy conversion")
            tally["qubit"] += 1
        require(f(zero) == 0, "normalization")
    return tally


def check_quadratic88(verbose=False, full=False):
    rng = Random(880405)
    counts = check_frames(full, rng)
    counts.update(three_qubits(full))
    for shape in [(2, 2, 2), (4, 4), (2, 4, 2), (3, 3, 3), (2, 3, 4), (5, 5), (8, 2)]:
        for i in range(8 if full else 2):
            c = generated(shape, [rng.choice(group(shape)) for _ in range(1+i % 3)])
            n, f = phases(shape, rng)
            counts.update(test_code(shape, c, f, n))
    # p=2. A full two-letter graph phase collapses under reduction.
    h = {(i, j): (-1)**(i*j) for i, j in product((0, 1), repeat=2)}
    require(rank(h, 241) == 2 and rank(h, 2) == 1, "bad prime loses a bit of rank")
    # Opposite labels on a square. No line separates the two full wires.
    y = {(a, b, a, b): (-1)**(a*b) for a, b in product((0, 1), repeat=2)}
    plain = dict.fromkeys(y, 1)
    cuts = {k for k in range(1, 15) if cut_rank(y, k) != cut_rank(plain, k)}
    require(cuts == {5, 10}, "only the two alternating subsets detect this phase")
    # In characteristic two, an isometry to a sum of hyperbolic planes
    # without any extra coordinate is impossible because the latter is alternating.
    require(any(sum(x) % 2 for x in group((2, 2))) and
            all((2*x*y) % 2 == 0 for x, y in group((2, 2))), "alternating obstruction")
    counts["controls"] += 3
    if verbose:
        print(counts)
    return dict(id="NUM-QUADRATIC-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 quadratic phases, reversible coordinate conversion, Fourier "
                            "support and all cut ranks over root-preserving finite fields")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_quadratic88(True, parser.parse_args().all_pairs))
