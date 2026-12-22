"""V88 normalized maxima, probability means and gap-only reconstruction."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from math import exp, fsum, isclose, log, log1p
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def mean(x):
    return sum(x, Q())/len(x)


def call(x, t):
    return mean([max(Q(), z-t) for z in x])


def curve(x, t):
    return call(x, t)-max(Q(), mean(x)-t)


def soft(x, y):
    return max(x, y)+log1p(exp(-abs(x-y)))


def peak(x):
    # Eight equiprobable integer values. Query only the curve on a
    # uniform grid containing the mean and all the knots.
    table = {Q(i, 8): curve(x, Q(i, 8)) for i in range(-48, 49)}
    h = max(table.values())
    if not h:
        return None
    t, = [t for t, y in table.items() if y == h]
    return t


def recover(x, tally):
    m = peak(x)
    if m is None:
        require(min(x) == max(x), "point mass")
        tally["constant"] += 1
        return
    require(m == mean(x), "missing mean")
    h = curve(x, m)
    tally["peak"] += 1
    grid = sorted(set(x) | {m, -6, 6})
    area = sum((b-a)*(curve(x, b)+curve(x, a))/2 for a, b in zip(grid, grid[1:]))
    require(2*area == mean([(v-m)**2 for v in x]), "area")
    tally["area"] += 1
    def restored(t):
        return curve(x, t)+max(0, m-t)
    for t in range(-6, 7):
        require(0 <= curve(x, t) <= h*(1-abs(m-t)/12), "chord")
        require(restored(t)-restored(t+1) == Q(sum(v > t for v in x), 8), "strict tail")
        tally["chord_tail"] += 2
    for k in (1, 3, 10, 100):
        for t in (Q(-13, 5), m, Q(11, 6)):
            # An integral reference, rounding the threshold, width one.
            a = round(k*t)
            j = (fsum(soft(k*i, a) for i in x)/8-soft(k*float(m), a))/k
            require(-1e-12 <= j and abs(j-curve(x, t)) <= (log(2)+0.5)/k+1e-12,
                    "integer sum approximation")
            tally["threshold"] += 1


def pair(x, y, tally):
    # The same two sample lists serve once as a compact finite family
    # and once as an equiprobable law. These are abstract scores.
    z = [a+b for a, b in zip(x, y, strict=True)]
    D = max(x)+max(y)-max(z)
    tau = exp(-D)
    s = max((exp(a-max(x))+exp(b-max(y)))/2 for a, b in zip(x, y, strict=True))
    require(2*s-1 <= tau+1e-12 and tau <= s*s+1e-12, "balanced defect")
    require((D == 0) == (s == 1), "simultaneous maximizing input")
    sums = [soft(a, b) for a, b in zip(x, y, strict=True)]
    j_mean = fsum(sums)/8-soft(float(mean(x)), float(mean(y)))
    j_max = max(sums)-soft(max(x), max(y))
    require(j_mean >= -1e-12 and j_max <= 1e-12, "opposite signs")
    require(isclose(j_mean, 0, abs_tol=1e-12) ==
            (len({a-b for a, b in zip(x, y, strict=True)}) == 1), "strict Jensen")
    require(isclose(j_max, 0, abs_tol=1e-12) == (D == 0), "optimizer equality")
    tally["sign"] += 5
    xi = max(abs(call(x, t)-call(y, t)) for t in range(-6, 7))
    w = mean([abs(a-b) for a, b in zip(sorted(x), sorted(y), strict=True)])
    require(w*w <= 24*xi, "Wasserstein bound")
    tally["distance"] += 1


def check_gap88(verbose=False, large=False):
    rng, tally = Random(880262), Counter()
    laws = [(0,)*8, (1,)*4+(5,)*4, (2,)*4+(4,)*4, (-1, 1)*4,
            (1, -1)*4, (0, 0, 0, 0, 0, 0, 0, 1), (-6, -6, 0, 0, 0, 0, 6, 6)]
    for _ in range(90 if large else 8):
        laws.append(tuple(rng.randint(-6, 6) for _ in range(8)))
    for x in laws:
        recover(x, tally)
    for x, y in product(laws[:12], repeat=2):
        pair(x, y, tally)
    for x, y in zip(laws, laws[1:]):
        pair(x, y, tally)
    for c in range(-5, 6):
        x = tuple(v+c for v in laws[3])
        require(peak(x)-peak(laws[3]) == c, "constant via random reference")
        tally["translate"] += 1
    require(peak(laws[3]) == peak(laws[4]) and
            peak(tuple(a+b for a, b in zip(laws[3], laws[4]))) is None and
            peak(tuple(a+a for a in laws[3])) == 0, "coupling")
    tally["joint"] += 1
    if verbose:
        print(dict(tally))
    return dict(id="NUM-GAP-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 scalar direct-sum bounds, Jensen equality, "
                            "gap-only recovery of bounded laws and correlations")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_gap88(True, parser.parse_args().all_pairs))
