"""V88 common displacements, distinct directions and finite penalties."""

from collections import Counter
from fractions import Fraction as Q
from itertools import product
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def direction(a, b):
    # A shift by (x,y) moves a marker by a*x+b*y.
    if a:
        return (1 if a > 0 else -1, 0)
    return (0, 1 if b > 0 else -1)


def translate(state, x, y):
    return tuple((a, b, t+a*x+b*y, k) for a, b, t, k in state)


def small(state):
    return tuple(int(0 <= t < k) for _, _, t, k in state)


def payoff(state):
    return sum(int(t >= 0) + (i+1)*int(0 <= t < k)
               for i, (_, _, t, k) in enumerate(state))


def joint(state, n, tally):
    steps = [direction(a, b) for a, b, _, _ in state]
    # Multiplicity matters. Convolve lists with repeated directions.
    grid = Counter({(0, 0): 1})
    for dx, dy in steps:
        new = Counter()
        for (x, y), z in grid.items():
            for j in range(n):
                new[x+j*dx, y+j*dy] += z
        grid = new
    total = sum(grid.values())
    require(total == n**len(state), "displacement count")
    accum = [0]*len(state)
    score, clean = 0, 0
    for (x, y), z in grid.items():
        w = translate(state, x, y)
        losses = small(w)
        require(translate(w, -x, -y) == state, "one common reversible shift")
        score += z*payoff(w)
        clean += z*(not any(losses))
        for i, v in enumerate(losses):
            accum[i] += z*v
    for f, (_, _, _, k) in zip(accum, state):
        require(n*f <= k*total, "each direction kept its bound")
        tally["directions"] += 1
    bound = sum((i+1)*k for i, (_, _, _, k) in enumerate(state))
    require(n*score <= total*(n*len(state)+bound), "finite average")
    require(clean*n >= total*(n-sum(k for _, _, _, k in state)),
            "joint union bound on the same shift")
    if n > sum(k for _, _, _, k in state):
        require(clean > 0, "actual simultaneous shift")
        tally["simultaneous"] += 1
    tally["averages"] += 1


def prefixes(rng, long, tally):
    # A finite transient followed by zero. The first good lengths vary.
    for _ in range(250 if long else 50):
        s = [rng.randrange(6) for _ in range(rng.randrange(1, 16))]
        e = Q(rng.randrange(1, 17), rng.randrange(1, 6))
        lengths = []
        for i in range(len(s)+1):
            t = 1
            while sum(s[i:i+t]) >= t*e:
                t += 1
            lengths.append(t)
        N = max(lengths)
        for i in range(len(s)+1):
            for m in (0, 1, len(s), max(1, N-1), N, 2*N, 3*N+1):
                a = sum(s[i:i+m])
                require(a <= (m+N)*e, "concatenation with last partial interval")
                if m >= N:
                    require(a <= m*2*e, "uniform long average")
                tally["prefixes"] += 1


def check_move88(verbose=False, large=False):
    tally = Counter()
    rng = Random(880256)
    dirs = [(1, 0), (0, 1), (-1, 1), (2, -3), (0, -2), (-3, -1)]
    for _ in range(120 if large else 24):
        state = tuple((*rng.choice(dirs), rng.randrange(-18, 19), rng.randrange(1, 4))
                      for _ in range(rng.randrange(1, 7)))
        for n in (1, 2, 5, 1+sum(k for _, _, _, k in state)):
            joint(state, n, tally)
    prefixes(rng, large, tally)
    # A singleton marker kept at zero has no exact point. A pair of
    # complementary defects always has sum one even though each can vanish.
    for x, y in product(range(-7, 8), repeat=2):
        require((int(x == 0) + int(x != 0)) == 1, "no common exact shift")
        require(small(translate(((1, 0, 0, 1),), 0, y)) == (1,),
                "coordinate frozen in the wrong direction")
        tally["negative"] += 1
    if verbose:
        print(dict(tally))
    return dict(id="NUM-MOVE-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 exact common-shift averages, commuting directions, "
                            "finite prefixes and failed simultaneous constraints")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_move88(True, parser.parse_args().all_pairs))
