"""V88, exact checks of the square of translations and its binary perimeter.

No claimed values are assigned to a general flat. All sizes, displacements,
bin capacities and floor effects are checked without floating point arithmetic.
"""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import ceil
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def bucket(r, s, a, t):
    def clamp(j):
        return min(max(j, 0), t-1)
    if r < a:
        return "W", clamp(s)
    if r >= t-a:
        return "E", clamp(s)
    if s < a:
        return "S", clamp(r)
    if s >= t-a:
        return "N", clamp(r)
    return None


def sites(side, j, m, t):
    # The bins use their lower tangential coordinate. The intervals
    # are [j,j+1) going up and (j,j+1] going down.
    if side in ("S", "E"):
        lo = (j*m+t-1)//t
        hi = ((j+1)*m+t-1)//t
    else:
        lo = j*m//t+1
        hi = (j+1)*m//t+1
    return range(lo, hi)


def point(side, i, m, t):
    # Coordinates multiplied by m to keep the arithmetic integral.
    if side == "N":
        return i*t, m*t
    if side == "S":
        return i*t, 0
    if side == "W":
        return 0, i*t
    return m*t, i*t


def baskets(limit):
    count = 0
    for t in range(3, limit+1):
        for m in range(1, 2*t+3):
            used = set()
            for side, j in product("WNSE", range(t)):
                ind = sites(side, j, m, t)
                require(len(ind) >= m//t, ("floor", side, j, m, t))
                for i in ind:
                    xy = point(side, i, m, t)
                    require(xy not in used, "corner used twice")
                    used.add(xy)
            require(len(used) == 4*m, "missing boundary sites")
            count += 1
    return count


def arrange(a, t, offsets, bits, nu, extra):
    core = set(product(range(a, t-a), repeat=2))
    changes = {z: (2*z[1]+1, z[0]-5) for z in core}
    total = tuple(sum(d[j] for d in changes.values()) for j in (0, 1))
    cap = nu*2*a*(a+1)*sum(bits)
    m = cap*t + extra
    load = Counter()
    used = set()
    for (dx, dy), b in zip(offsets, bits):
        seen, shift = set(), [0, 0]
        for x, y in product(range(t), repeat=2):
            r, s = x+dx, y+dy
            key = bucket(r, s, a, t)
            if key is None:
                seen.add((r, s))
                for k, v in enumerate(changes[r, s]):
                    shift[k] += v
                continue
            side, j = key
            loc = sites(side, j, m, t)
            need = nu*b
            require(load[key]+need <= cap <= len(loc), ("capacity", key))
            for i in loc[load[key]:load[key]+need]:
                dst = point(side, i, m, t)
                require(dst not in used, "bit collision")
                used.add(dst)
                cost = abs(dst[0]-m*r)+abs(dst[1]-m*s)
                require(cost <= (2*a+2)*m, ("movement", key, cost))
            load[key] += need
        require(seen == core and tuple(shift) == total, "mean displacement depends on leg")
    require(len(used) == nu*sum(bits)*(t*t-len(core)), "boundary multiplicities")


def rounding(limit, rng):
    n = 0
    for _ in range(limit):
        # Dummy parameters satisfy a < alpha < b. The height h may be
        # much larger than the precision. nu0 is chosen independently.
        a = F(rng.randint(0, 30), 3)
        b = a+F(rng.randint(1, 40), 9)
        alpha = (a+b)/2
        cap = rng.randint(1, 250)
        loss = rng.randint(1, 40)
        h = rng.randint(1, 4000)
        t = 2+max(int(4*(cap+1)/alpha), int(2*loss/(alpha-a)))
        nu0 = rng.randint(1, 501)
        for factor in (1000, 4001):
            m = ceil(alpha*nu0*t*t)*factor
            N = 4*m
            nu = nu0*(N//(alpha*nu0*t*t))
            D = nu*t*t
            require(0 < nu and nu % nu0 == 0, "power alignment")
            require(m//t >= nu*cap, "rounded capacity")
            require(b*D > N >= alpha*D, "precision")
            require((a+F(loss, t))*D+F(t*t, 2) <= N-1, "absolute sum")
            require(h*D <= N*N, "coefficient cap")
            require(2*alpha*D >= N, "loss per site")
            n += 1
    return n


def check_perimeter88(verbose=False, full=False):
    rng = Random(880021)
    counts = dict(baskets=baskets(43 if full else 10), translations=0,
                  rounding=rounding(1500 if full else 100, rng))
    # Include extreme offsets, collisions at an input site and zero-length codes.
    for a in range(1, 5 if full else 3):
        for gap in (1, 2, 5, 11) if full else (1, 4):
            t = 2*a+gap
            for _ in range(15 if full else 3):
                v = [(-a, -a), (-a, -a), (a, a), (-a, a), (a, -a)]
                v += [(rng.randint(-a, a), rng.randint(-a, a)) for _ in range(6)]
                bits = [2, 3, 0, 1, 3]+[rng.randint(0, 4) for _ in range(6)]
                arrange(a, t, v, bits, rng.randint(1, 4), rng.randrange(t))
                counts["translations"] += 1
    if verbose:
        print(counts)
    return dict(id="NUM-PERIMETER-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 exact perimeter capacity, translations, alphabet packing and power rounding")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_perimeter88(True, parser.parse_args().all_pairs))
