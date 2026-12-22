"""V88, bounded forward tests and recovery of a simultaneous row."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

if __package__:
    from .tracegap88 import GROUP, ONE, SUBS, action, cosets, inv, mul, orbits
    from .line87 import require
else:
    from tracegap88 import GROUP, ONE, SUBS, action, cosets, inv, mul, orbits
    from line87 import require


def box(rng, tally, q, d):
    side = q*(q-1)+1
    slopes = []
    for _ in range(q):
        cuts = sorted([0, 100]+[rng.randint(0, 100) for _ in range(d-1)])
        slopes.append(tuple(j-i for i, j in zip(cuts, cuts[1:])))
    offsets = [rng.randint(1, 50) for _ in range(q)]
    if rng.randrange(3) == 0:
        offsets = [7]*q
    if rng.randrange(4) == 0:
        slopes[-1] = slopes[0]
    bad = set()
    for x in product(range(side), repeat=d):
        vals = [c+sum(a*b for a, b in zip(s, x)) for c, s in zip(offsets, slopes)]
        base = min(vals)
        diff = [min(v+s[i] for v, s in zip(vals, slopes))-base for i in range(d)]
        gap = 100-sum(diff)
        require(0 <= gap <= 100 and min(diff) >= 0, "row mass")
        for p, val in enumerate(vals):
            if val != base:
                continue
            require(sum(abs(a-b) for a, b in zip(slopes[p], diff)) == gap, "exact error")
            if gap == 0:
                require(tuple(diff) == slopes[p], "certificate")
        if gap:
            p = vals.index(base)
            i = next(i for i in range(d) if diff[i] < slopes[p][i])
            r = next(r for r in range(q) if vals[r]+slopes[r][i]-base == diff[i])
            j = max(range(d), key=lambda k: slopes[p][k]-slopes[r][k])
            key = p, r, x[:j]+x[j+1:]
            require(key not in bad and p != r, "single switch per line")
            bad.add(key)
        tally["deficit" if gap else "accepted"] += 1
    require(len(bad) <= q*(q-1)*side**(d-1) < side**d, "box bound")
    tally["full boxes"] += 1


def split(rng, tally):
    # Rational exponential coordinates, two or three independent inputs.
    d = rng.choice((2, 3))
    weights = [{g: rng.randint(1, 19) for g in GROUP} for _ in range(d)]
    costs = {z: Q(rng.randint(0, 6), 7) for z in GROUP}
    c = [Q(sum(w.values()), 1+sum(w.values())) for w in weights]
    row = {z: [Q(w[mul(z, inv(t))], sum(w.values())) for w in weights for t in GROUP]
           for z in GROUP}
    size = d*len(GROUP)

    def loss(m):
        return min(costs[z]+sum(t*s for t, s in zip(row[z], m)) for z in GROUP)

    # Query the minimum, without choosing its label.
    for _ in range(50):
        base = [rng.randrange(61) for _ in range(size)]
        left = loss(base)
        r = []
        for i in range(size):
            base[i] += 1
            r.append(loss(base)-left)
            base[i] -= 1
        if sum(r) == d:
            break
    require(sum(r) == d, "fixed-seed finite search")
    reading = {(j, s): c[j]/(1-c[j])*r[6*j+GROUP.index(inv(s))]
               for j in range(d) for s in GROUP}
    require(any(all(reading[j, s] == w[mul(z, s)] for j, w in enumerate(weights)
                    for s in GROUP) for z in GROUP), "one orientation on the full array")
    tally["joint readings"] += 1


def classes(rng, tally, j, dec):
    places = cosets(dec)
    parts = orbits(j, places)
    score = {g: 1000 if g in j else 1 for g in GROUP}
    mass = sum(score.values())
    intercepts = {z: rng.randint(1, 11) for z in places}
    price = {}
    for t in places:
        price[t] = {z: intercepts[z]+100*Q(
            sum(score[g] for g in GROUP if action(inv(g), z) != t), mass)
            for z in places}
    for t, u in product(places, repeat=2):
        add = min(price[t][z]+price[u][z] for z in places) == (
            min(price[t].values())+min(price[u].values()))
        require(add == any(t in a and u in a for a in parts), "label compatibility")
        tally["pairs"] += 1
    uncovered = set(places)
    for part in parts:
        z = min(part, key=intercepts.get)
        for t in part:
            require(price[t][z] == min(price[t].values()), "one representative")
            uncovered.discard(t)
        require(all(price[t][p] > min(price[t].values()) for t in part
                    for p in set(places)-set(part)), "necessary representative")
        tally["representatives"] += 1
    require(not uncovered, "all classes")


def check_lossgrid88(verbose=False, large=False):
    rng = Random(880081)
    tally = Counter()
    for _ in range(16 if large else 2):
        for q, d in ((1, 3), (2, 4), (3, 3), (4, 3), (5, 2)):
            box(rng, tally, q, d)
    for _ in range(70 if large else 6):
        split(rng, tally)
    for j, dec in product(SUBS, repeat=2):
        classes(rng, tally, j, dec)
    require(min(tally["accepted"], tally["deficit"]) > 0, "nontrivial")
    # Taking separate minima at a tie can yield a false row.
    pair = ((Q(1, 4), Q(3, 4)), (Q(3, 4), Q(1, 4)))
    apparent = tuple(map(min, zip(*pair)))
    require(sum(apparent) == Q(1, 2) and apparent not in pair, "tie defect")
    tally["ties"] += 1
    if verbose:
        print(dict(tally))
    return dict(id="NUM-LOSSGRID-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 box certificate, error identity, split joint recovery "
                            "and necessary representatives in exact finite models")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_lossgrid88(True, parser.parse_args().large))
