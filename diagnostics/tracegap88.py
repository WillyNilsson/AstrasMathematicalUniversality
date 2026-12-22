"""V88, complementary divisibility in trace arrays. Exact finite controls."""
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


GROUP = tuple(permutations(range(3)))
ONE = GROUP[0]


def mul(x, y):
    return tuple(x[j] for j in y)


def inv(x):
    return tuple(x.index(j) for j in range(3))


def action(x, z):
    return frozenset(mul(x, i) for i in z)


def cosets(sub):
    return list(dict.fromkeys(action(i, sub) for i in GROUP))


def orbits(sub, places):
    return list(dict.fromkeys(frozenset(action(j, z) for j in sub) for z in places))


SUBS = [(ONE,), (ONE, GROUP[1]), (ONE, GROUP[2]), (ONE, GROUP[5]),
        (ONE, GROUP[3], GROUP[4]), GROUP]


def symmetry(rng, tally, j, dec, m):
    places = cosets(dec)
    parts = orbits(j, places)
    # Positive weights constant on left J-cosets, with J the unique highest one.
    w = {g: (1 + next(i for i, t in enumerate(cosets(j)) if inv(g) in t))
         for g in GROUP}
    w = {g: (8 if g in j else x)**m for g, x in w.items()}
    norm = sum(w.values())
    require(all(w[mul(t, g)] == w[g] for t in j for g in GROUP), "left stabilizer")
    intercept = {z: rng.randint(1, 23) for z in places}
    base = min(intercept.values())
    patterns = set()
    for part in parts:
        patterns.add(tuple(int(z in part) for z in places))
    patterns.add(tuple(rng.randint(0, 1) for _ in places))
    for pat in sorted(patterns):
        b = dict(zip(places, pat))
        l = {z: Q(sum(w[g]*b[action(inv(g), z)] for g in GROUP), norm) for z in places}
        for part in parts:
            require(len({l[z] for z in part}) == 1, "same orbit")
        for a in GROUP:
            val = sum(w[mul(a, g)]*b[action(inv(g), places[0])] for g in GROUP)
            require(Q(val, norm) == l[action(a, places[0])], "place orientation")
            tally["transport"] += 1
        lo, hi = min(l.values()), max(l.values())
        if len(parts) == 1:
            require(lo == hi == Q(sum(pat), len(places)), "transitive")
        if frozenset(z for z in places if b[z]) in parts and len(parts) > 1:
            require(hi-lo >= 2*Q(sum(w[g] for g in j), norm)-1, "concentration")
        require(sum(l.values()) == sum(pat), "average slope")
        cost = lambda k, z: intercept[z]+k*l[z]
        rev = lambda k, z: intercept[z]+k*(1-l[z])
        cap = min(intercept[z] for z in places if l[z] == lo)
        bar = min(intercept[z] for z in places if l[z] == hi)
        for k in (0, 1, 13, 24*norm, 24*norm+1):
            a = min(cost(k, z) for z in places)
            c = min(rev(k, z) for z in places)
            pair = min(cost(k, z)+rev(k, z) for z in places)
            diff = pair-a-c
            require(pair == 2*base+k, "paired total")
            require(max(0, k*(hi-lo)-cap-bar+2*base) <= diff <= k*(hi-lo),
                    "pair interval")
            if k >= 24*norm:
                require(a == cap+k*lo and c == bar+k*(1-hi), "affine tails")
            tally["positive" if diff else "additive"] += 1


def times(x, y, p):
    # The basis is 1, i, sqrt(p), i*sqrt(p) over Q.
    out = [0]*4
    for a, b in product(range(4), repeat=2):
        out[a ^ b] += x[a]*y[b]*(-1 if a & b & 1 else 1)*(p if a & b & 2 else 1)
    return tuple(out)


BASIS = [tuple(int(i == k) for i in range(4)) for k in range(4)]


def det(x):
    def term(perm):
        neg = sum(a > b for i, a in enumerate(perm) for b in perm[i+1:])
        return (-1)**neg * prod(x[i][a] for i, a in enumerate(perm))
    return sum(map(term, permutations(range(4))))


def trace(x, p):
    return [[4*times(times(x, u, p), v, p)[0] for u in BASIS] for v in BASIS]


def order(n, p):
    require(n, "nonzero determinant")
    count = 0
    while n % p == 0:
        n //= p
        count += 1
    return count


def ramified(rng, tally, length):
    for p, a, b in [(5, 2, 1), (13, 3, 2), (17, 4, 1), (29, 5, 2)]:
        elem, comp = (a, b, 0, 0), (a, -b, 0, 0)
        require(times(elem, comp, p) == (p, 0, 0, 0), "complements")
        require(order(det(trace(BASIS[0], p)), p) == 2, "ramified tags")
        t = -a*pow(b, -1, p) % p
        for n in range(1, length+1):
            mod = p**n
            t = (t-(t*t+1)*pow(2*t, -1, mod)) % mod
            require((t*t+1) % mod == 0, "root lift")
            plus = (pow(2, -1, mod), pow(2*t, -1, mod), 0, 0)
            minus = (1-plus[0], -plus[1], 0, 0)
            for u, v in product((plus, minus), repeat=2):
                check = times(u, v, p)
                target = u if u == v else (0,)*4
                require(all((s-t) % mod == 0 for s, t in zip(check, target)), "projectors")
                tally["projectors"] += 1
            x = tuple(rng.randint(-15, 15) for _ in range(4))
            x = x if any(x) else BASIS[0]
            for u, v in product(BASIS, repeat=2):
                c = times(times(x, times(plus, u, p), p), times(minus, v, p), p)
                require(4*c[0] % mod == 0, "zero cross block")
                tally["separate blocks"] += 1
            before = order(det(trace(x, p)), p)
            for step in (elem, comp):
                y = x
                for _ in range(n):
                    y = times(y, step, p)
                after = order(det(trace(y, p)), p)
                require(Q(after-before, 4) == Q(n, 2), "matrix slope")
                tally["matrix slopes"] += 1


def check_tracegap88(verbose=False, large=False):
    rng = Random(880080)
    tally = Counter()
    for j, dec, m in product(SUBS, SUBS, (1, 2, 3, 7, 18) if large else (1, 7)):
        symmetry(rng, tally, j, dec, m)
    ramified(rng, tally, 31 if large else 5)
    require(min(tally["additive"], tally["positive"]) > 0, "both branches")
    # Two equal totals and all pure-power inequalities allow a wrong matching.
    for n in range(1, 41):
        require(2*2**n <= 1+3**n and 2*2 > 1*3, "mixed product needed")
        tally["pure power control"] += 1
    if verbose:
        print(dict(tally))
    return dict(id="NUM-TRACEGAP-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 noncommuting symmetry, complementary scalar patterns, "
                            "affine tails and split ramified trace matrices")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_tracegap88(True, parser.parse_args().large))
