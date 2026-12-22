"""V88 per-place cap tests. Deterministic masks and exact integer arithmetic."""

from collections import Counter
from itertools import product
from math import prod

if __package__:
    from .line87 import require
    from .ports88 import generated, group, radix, reverse
else:
    from line87 import require
    from ports88 import generated, group, radix, reverse


def mask_set(d):
    """Permute digits by cyclic shifts, then sign each possible symbol."""
    p, m = radix(d)
    for shift in product(range(p), repeat=m):
        lookup = []
        for v in range(d):
            y = reverse(v, d)
            lookup.append(sum(((y//p**i + shift[i]) % p)*p**i for i in range(m)))
        for signs in product((-1, 1), repeat=d):
            yield tuple(zip(lookup, signs))


def measure(shape, used, check, full):
    """First 'used' symbols internal. The rest are exterior. Keep 3 spectator
    indices, whose values depend jointly on all internal digits, even for
    inputs split across copies. Treat real and imaginary parts separately."""
    width = prod(shape[:used])
    terms = 5 if full else 3
    tests = []
    norm = []
    active = {tuple(reverse(x, d) for x, d in zip(w, shape[:used])) for w in check}
    for t in range(terms):
        value = {}
        for i, x in enumerate(group(shape[:used])):
            value[x] = tuple(((i+3)**2*(l+t+1)+7*l*(i+t)+t*i**3) % 17 - 8
                             for l in range(6))
        if t == 0:
            value = {w: (int(w in active), 0, 0, 0, 0, 0) for w in value}
        tests.append(value)
        norm.append(sum(k*k for v in value.values() for k in v))
    require(min(norm) > 0, "positive input norms")
    sums, masks, good = [0]*terms, 0, 0
    for choices in product(*(mask_set(d) for d in shape[:used])):
        rows = {}
        for x in check:
            u, eps = zip(*(a[v] for a, v in zip(choices, x)))
            rows.setdefault(x[used:], []).append((u, prod(eps)))
        ok = True
        for t, value in enumerate(tests):
            energy = sum(sum(s*value[u][i] for u, s in row)**2
                         for row in rows.values() for i in range(6))
            sums[t] += energy
            ok &= energy*width <= terms*norm[t]*len(check)
        good += int(ok)
        masks += 1
    for a, n in zip(sums, norm):
        require(a*width == masks*len(check)*n, "all-mask spectator second moment")
    require(good > 0, "one simultaneous mask for the whole list")
    return masks, good


def check_caps88(verbose=False, full=False):
    tally = Counter()
    shapes = [
        ((2, 2), 2, [(1, 1)]),
        ((2, 2, 2), 2, [(1, 1, 0), (0, 1, 1)]),
        ((2, 2, 2), 3, [(1, 1, 0), (0, 1, 1)]),
        ((4,), 1, [(2,)]),
    ]
    if full:
        shapes.extend([
            ((4, 4), 2, [(2, 1)]),
            ((2, 2, 2, 2), 4, [(1, 1, 0, 0), (0, 0, 1, 1)]),
            ((4, 2, 2), 2, [(2, 1, 0), (1, 1, 1)]),
        ])
    for shape, used, gen in shapes:
        check = generated(shape, gen)
        masks, good = measure(shape, used, check, full)
        if (shape, used) == ((4, 4), 2):
            require(good < masks, "some masks fail on an aligned term")
        tally["mask"] += masks
        tally["family"] += 1
        if verbose:
            print("shape", shape, "connected", used, "masks", masks, "common", good)

    # Every singleton bound can be strictly smaller than the joint one.
    # A two-coordinate probe sees either the sum or the difference of the
    # entries, also after permuting. The two inputs need opposite signs.
    pair = ((1, 1), (1, -1))
    readings = [tuple(sum(s*t for s, t in zip(a, u))**2 for u in pair)
                for a in product((-1, 1), repeat=2)]
    require(min(max(v) for v in readings) == 4, "simultaneous factor two needed")
    require(all(sum(v) == 4 for v in readings), "individual mean squared energy two")
    # Arbitrary input to the unnormalized diagonal check. The exact
    # squared operator norm is 2. Average squared gain is 2/4.
    require((1+1)**2 * 4 > 2 * (1**2+1**2), "average is no operator bound")
    tally["negative"] += 2

    # n=(a,b,c)/(a+b+c). Verify the estimate after clearing denominators.
    for a, b, c in product(range(1, 4 if full else 3), repeat=3):
        for lim in range(1, 4):
            for x, y, z in product(range(-4*lim, lim+1), repeat=3):
                if a*x+b*y+c*z >= 0:
                    require(a*(lim-x) <= (a+b+c)*lim, "one-place bound")
                    tally["place"] += 1
            require(a*(-(b+c)*lim) + b*(a*lim) + c*(a*lim) == 0,
                    "same upper bound a*lim at other places, sharp by cancellation")
            tally["sharp"] += 1

    # No point among the old choice or two improvers dominates old while
    # attaining the cap. A half mixture of the improvers does both.
    choices = ((2, 2, 0), (4, 0, 1), (0, 4, 1))
    target = (2, 2, 1)
    require(not any(all(x >= y for x, y in zip(v, target)) for v in choices),
            "no single dominating point with cap")
    require(tuple(a+b for a, b in zip(*choices[1:])) == tuple(2*t for t in target),
            "common mixture with cap")
    limit = 10 if full else 5
    for weights in product(range(limit), repeat=3):
        def score(v):
            return sum(x*y for x, y in zip(weights, v))
        require(max(map(score, choices)) >= score(target), "product test")
        tally["product"] += 1
    if verbose:
        print(tally)
    return dict(id="NUM-CAPS-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 masks with correlated spectators, simultaneous control, "
                            "sharp weighted shortfall, independent product and mixture tests")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_caps88(True, parser.parse_args().all_pairs))
