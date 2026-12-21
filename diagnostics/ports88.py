"""V88 abelian ports. Exact subgroup and box enumerations, no price oracle."""

from collections import Counter
from itertools import permutations, product
from math import lcm, prod
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def group(shape):
    return tuple(product(*(range(d) for d in shape)))


def generated(shape, generators):
    c = {tuple(0 for _ in shape)}
    for g in generators:
        c = {tuple((x+i*y) % m for x, y, m in zip(w, g, shape))
             for i in range(lcm(*shape)) for w in c}
    return tuple(sorted(c))


def dual(shape, c):
    m = lcm(*shape)
    return tuple(v for v in group(shape)
                 if all(sum(x*y*(m//d) for x, y, d in zip(w, v, shape)) % m == 0
                        for w in c))


def radix(d):
    p = next(p for p in range(2, d+1) if d % p == 0)
    x, m = d, 0
    while x % p == 0:
        m += 1
        x //= p
    require(x == 1, "cyclic alphabet must have prime power order")
    return p, m


def reverse(x, d):
    p, m = radix(d)
    y = 0
    for _ in range(m):
        y, x = y*p + x % p, x//p
    return y


def digit_map(d, rng):
    p, m = radix(d)
    shifts = [rng.randrange(p) for _ in range(m)]
    return [sum(((x//p**i+s) % p)*p**i for i, s in enumerate(shifts)) for x in range(d)]


def gains(shape, c, order):
    """High digits supplied as input. Use cardinalities, without logarithms."""
    old, gain = [], [0]*len(order)
    for j in order:
        projected = {}
        for word in c:
            projected.setdefault(tuple(word[i] for i in old), set()).add(word[j])
        g = len(next(iter(projected.values())))
        gain[j] = g
        low = shape[j]//g
        for symbols in projected.values():
            require(len({x % low for x in symbols}) == 1, "low digits determined")
            require({x//low for x in symbols} == set(range(g)), "high digits free")
        old.append(j)
    reads = {tuple(x//(d//g) for x, d, g in zip(w, shape, gain)) for w in c}
    require(len(reads) == len(c) == prod(gain), "incoming digits give one codeword")
    return gain


def check_code(shape, c):
    b = dual(shape, c)
    require(len(c)*len(b) == prod(shape), "code and annihilator sizes")
    count = 0
    for order in permutations(range(len(shape))):
        x = gains(shape, c, order)
        y = gains(shape, b, order[::-1])
        for d, a, h in zip(shape, x, y):
            require(a*h == d, "complementary exponents at each port")
            readings = {(v//h, reverse(v, d)//a) for v in range(d)}
            require(len(readings) == d, "one reversal works on this cut")
        count += 1
    return count


def boundaries(shape, c, rng):
    """Brute force over internal tile words and completions, without a sweep."""
    r, side = len(shape), 2
    box = tuple(product(range(side), repeat=r))
    checks = {}
    maps = {}
    for i, o in enumerate(box):
        for j in range(r):
            y = tuple(x+int(k == j) for k, x in enumerate(o))
            checks.setdefault(y, {})[j] = i
            maps[i, j] = digit_map(shape[j], rng)
    b = dual(shape, c)
    lookup = []
    external = []
    for edge in checks.values():
        idx = {}
        missing = [j for j in range(r) if j not in edge]
        external += missing
        for w in b:
            key = tuple(w[j] for j in edge)
            idx.setdefault(key, []).append(tuple(w[j] for j in missing))
        lookup.append((edge, idx))
    support = set()
    for words in product(c, repeat=len(box)):
        opts = []
        for edge, idx in lookup:
            key = tuple(reverse(maps[i, j][words[i][j]], shape[j]) for j, i in edge.items())
            if key not in idx:
                break
            opts.append(idx[key])
        else:
            for blocks in product(*opts):
                out = sum(blocks, ())
                require(out not in support, "uniqueness of the interior even before signing")
                support.add(out)
    require(len(support) == len(b)**(len(checks)-len(box)), "external support count")
    for order in permutations(range(r)):
        x = gains(shape, c, order)
        inputs = {tuple(v//x[j] for v, j in zip(out, external)) for out in support}
        require(len(inputs) == len(support) == prod(shape[j]//x[j] for j in external),
                "all sweeps work on this same boundary")
    return len(support)


def orthogonal_control():
    # A full port sign mask is independent for each symbol. Enumerating
    # every such mask and both shifts on four binary ports of two tiles
    # checks the second moment and the cancellation of distinct assignments.
    a = (2, 1, -3, 5)
    b = (0, 4, -1, 2)
    perms = list(product((0, 1), repeat=4))
    total = cnt = 0
    for p, q, r, s in perms:
        for mask in product((1, -1), repeat=8):
            c = 0
            for u, v in product((0, 1), repeat=2):
                x = a[2*(u ^ p)+(v ^ q)]
                y = b[2*(u ^ r)+(v ^ s)]
                c += mask[u]*mask[2+v]*mask[4+u]*mask[6+v]*x*y
            total += c*c
            cnt += 1
    require(4*total == cnt*sum(x*x for x in a)*sum(y*y for y in b), "second moment")
    return cnt


def check_ports88(verbose=False, full=False):
    rng, counts = Random(88033), Counter()
    for shape in [(4, 4), (8, 2), (3, 4), (9, 3), (2, 4, 2), (4, 4, 2), (2, 2, 2, 2)]:
        words = group(shape)
        gen = list(words) if full else rng.sample(words, 3)
        codes = {generated(shape, [v]) for v in gen}
        codes.update(generated(shape, rng.choices(words, k=2)) for _ in range(32 if full else 2))
        for c in sorted(codes):
            counts["orders"] += check_code(shape, c)
    out = 0
    for shape, g in [((4, 4), (1, 2)), ((4, 4), (2, 2)), ((4, 4), (2, 1)),
                     ((2, 2), (1, 1)), ((4, 2), (1, 1)), ((9, 3), (3, 1))]:
        for _ in range(5 if full else 1):
            out += boundaries(shape, generated(shape, [g]), rng)
            counts["box"] += 1
    if full:
        cube = (2, 2, 2)
        out += boundaries(cube, generated(cube, [(1, 0, 1), (0, 1, 1)]), rng)
        counts["box"] += 1
    counts["sign-shift"] += orthogonal_control()
    # At split 1+1 the identity leaves one bit unread.
    require(len({(v//2, v//2) for v in range(4)}) == 2, "wrong port permutation")
    counts["negative"] += 1
    if verbose:
        print(counts, "external words", out)
    return dict(id="NUM-PORTS-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 greedy digits for codes and annihilators, exhaustive boxes, "
                            "randomized contraction second moment by enumeration")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_ports88(True, parser.parse_args().all_pairs))
