"""V88, exact controls on Galois orbit geometry and the trace identity."""

from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def group(n):
    gs = list(permutations(range(n)))
    index = {x: i for i, x in enumerate(gs)}
    return [[index[tuple(x[i] for i in y)] for y in gs] for x in gs]


def subgroups(table):
    def generate(old, element):
        known = set(old)
        queue = list(old)
        while queue:
            i = queue.pop()
            for j in (*old, element):
                g = table[i][j]
                if g not in known:
                    known.add(g)
                    queue.append(g)
        return frozenset(known)

    one = frozenset([0])
    out, queue = {one}, [one]
    while queue:
        old = queue.pop()
        for i in range(len(table)):
            if i not in old:
                new = generate(old, i)
                if new not in out:
                    out.add(new)
                    queue.append(new)
    return sorted(out, key=lambda x: (len(x), sorted(x)))


def partition(table, j, d):
    # Places are gD. Local colors on that place are JgD.
    g = range(len(table))
    coset = [frozenset(table[a][b] for b in d) for a in g]
    double = [frozenset(table[b][c] for b in j for c in coset[a]) for a in g]
    places = [min(x) for x in set(coset)]
    require(len(places)*len(d) == len(g), "place count")
    for a in places:
        orbit = {min(coset[table[b][a]]) for b in j}
        require(orbit == {b for b in places if double[b] == double[a]}, "orbit action")
        # A tensor with geometric gap five off J and scalar gap seven off aD.
        # The zero score survives precisely on the J-orbit of aD.
        for b in places:
            best = max(-(0 if s in j else 5) -
                       (0 if coset[table[s][a]] == coset[b] else 7) for s in g)
            require((best == 0) == (b in orbit), "selector with scalar cutoff")
        via_group = Fraction(len(double[a]), len(g))
        via_places = Fraction(len(orbit), len(places))
        require(via_places == via_group, "forced orbit mass")
        if len(d) == 1:
            require(via_places == Fraction(len(j), len(g)), "split mass")
    require(sum(len(x) for x in set(double)) == len(g), "unit total mass")
    # Negative control: using just the tensor and omitting the scalar cutoff
    # gives a constant maximum even when the orbits are different.
    if len(set(double)) > 1:
        require({max(-5*int(s not in j) for s in g) for _ in places} == {0}, "no cutoff")
        return "multiple"
    return "one"


def gaussian_mul(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c


def gaussian_power(x, n):
    t = 1, 0
    for _ in range(n):
        t = gaussian_mul(t, x)
    return t


def valuation(x, sign):
    # At (2+sign*i).  Division multiplies by (2-sign*i)/5.
    require(x != (0, 0), "finite valuation input")
    r = 0
    while True:
        a, b = gaussian_mul(x, (2, -sign))
        if a % 5 or b % 5:
            return r
        x = a//5, b//5
        r += 1


def trace_case(k, m, rng):
    x = rng.randint(1, 40), rng.randint(-40, 40)
    v, u = valuation(x, 1), valuation(x, -1)
    selector = gaussian_power((2, -1), v+2)
    a = gaussian_power(gaussian_mul(selector, x), m)
    require(valuation(a, 1) == m*v and valuation(a, -1) == m*(u+v+2),
            "isolate the chosen split valuation")
    ans = []
    for bits in product(range(2), repeat=k):
        tag = gaussian_power((0, 1), sum(bits))
        expected = 2*gaussian_mul(tag, a)[0], 0
        # Independently apply the two tag columns to each conjugate.
        cols = []
        for sign in (-1, 1):
            t = a[0], sign*a[1]
            for bit in bits:
                if bit:
                    t = gaussian_mul(t, (0, sign))
            cols.append(t)
        require(tuple(sum(pair) for pair in zip(*cols)) == expected, "trace tag matrix")
        if expected != (0, 0):
            ans.append(valuation(expected, 1))
    require(min(ans) == m*v, "unimodular at the chosen split prime")


def check_orbit88(verbose=False, full=False):
    counts, rng = Counter(), Random(88025)
    for n in ((2, 3, 4) if full else (2, 3)):
        table = group(n)
        subs = subgroups(table)
        require(len(subs) == {2: 2, 3: 6, 4: 30}[n], "subgroup enumeration")
        for j, d in product(subs, repeat=2):
            counts[partition(table, j, d)] += 1
    for k in (range(1, 6) if full else (1, 3)):
        for m in (range(1, 33) if full else (1, 4)):
            for _ in range(5 if full else 2):
                trace_case(k, m, rng)
                counts["trace"] += 1
    if verbose:
        print(counts)
    return dict(id="NUM-ORBIT-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 Galois double cosets, scalar place selectors, forced "
                            "masses and Gaussian trace at a split prime")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_orbit88(True, parser.parse_args().all_pairs))
