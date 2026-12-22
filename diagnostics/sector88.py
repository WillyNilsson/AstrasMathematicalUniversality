"""V88 prescribed exterior and symmetric sectors, including cancellations."""

from collections import Counter
from itertools import combinations, product
from math import log, sqrt
from random import Random

if __package__:
    from .line87 import require
    from .valued88 import det, exact_sectors, order
else:
    from line87 import require
    from valued88 import det, exact_sectors, order


def all_costs(a, p, depth):
    r, s = len(a[0]), len(a)
    edges = {}
    for b in combinations(range(s), r):
        z = det([a[i] for i in b])
        if z:
            edges[tuple(int(i in b) for i in range(s))] = order(z, p)
    out = [{(0,)*s: 0}]
    for _ in range(depth):
        tab = {}
        for k, x in out[-1].items():
            for e, h in edges.items():
                y = tuple(i+j for i, j in zip(k, e))
                if y not in tab or x+h < tab[y]:
                    tab[y] = x+h
        out.append(tab)
    return out


def base_tests(rng, count, large):
    for p in (2, 3, 5):
        for r in (2, 3):
            for _ in range(10 if large else 3):
                a = [tuple(int(i == j) for i in range(r)) for j in range(r)]
                a += [tuple(rng.randint(-2, 2)*p**rng.randrange(3)
                            for _ in range(r)) for j in range(3)]
                costs = all_costs(a, p, 6 if large else 4)
                pairs = [(1, 2), (1, 3), (2, 2)]
                for n, b in pairs+([(2, 3), (3, 2)] if large else []):
                    # Walk backwards: a divisible demand in the larger problem
                    # must exist at the smaller length without a valuation gap.
                    for k, v in costs[n*b].items():
                        if all(z % b == 0 for z in k):
                            x = tuple(z//b for z in k)
                            require(x in costs[n] and b*costs[n][x] == v, "integral packing")
                            count["packing"] += 1


def split_tests(a, p, bose, count, depth):
    data = {}
    for n in range(1, depth+1):
        block = data[n] = exact_sectors(a, p, n, bose, 4 if bose else 2*n)
        if n == 1:
            continue
        if bose:
            for d in range(5):
                for i, j in product(range(d+1), repeat=2):
                    # Every matrix in this call has all four entries nonzero.
                    require((i, d-i, j, d-j) in block, "every feasible requested sector")
                    count["feasible"] += 1
        for m in range(1, n):
            lo = Counter()
            hi = Counter()
            for k, u in data[m].items():
                for j, v in data[n-m].items():
                    t = tuple(x+y for x, y in zip(k, j))
                    if bose and t[0]+t[1] > 4:
                        continue
                    lo[t] = max(lo[t], u*v)
                    hi[t] += u*v
            require(set(block) == set(lo), "splitting supports")
            for t, w in block.items():
                require(lo[t] <= w <= hi[t], "exact split by scalar totals")
                count["split"] += 1
    return data


def check_sector88(verbose=False, large=False):
    rng = Random(880041)
    count = Counter()
    base_tests(rng, count, large)
    fail = [[1, 1], [1, -1]]
    k = (1, 1, 1, 1)
    require(k not in exact_sectors(fail, 2, 1, True, 2), "mixed coefficient cancels")
    require(k in exact_sectors(fail, 2, 2, True, 2), "two copies restore coefficient")
    count["counterexample"] += 2
    ex = []
    for p in (2, 3, 5):
        for v in range(1, 5 if large else 3):
            q = p**v
            a = [[1, 1], [1, 1+q]]
            for bose in (False, True):
                sectors = split_tests(a, p, bose, count, 4 if large else 3)
                for n in range(2, len(sectors)+1, 2):
                    val = log(sectors[n][(n//2,)*4])/n
                    if bose:
                        x = (1+q+sqrt(q*q-q+1))/q
                        require(abs(1/(x-1)+1/(q*x-1)-1) < 1.e-12, "power optimizer")
                        dual = log(x)-log(1-1/x)-log(1-1/(q*x))
                    else:
                        dual = 2*log(1+1/sqrt(q))
                    require(-1.e-12 <= dual-val <= 4*log(2*n+1)+1.e-12, "fixed sector")
                    count["dual"] += 1
                    if v == 1 and p == 2:
                        ex.append((bose, n, val, dual))
    if verbose:
        print(count)
        print(ex)
    return dict(id="NUM-SECTOR-088", kind="research", status="passed",
                cases_checked=sum(count.values()),
                description="V88 exact prescribed-degree packing, split bounds, feasible "
                            "powers, a cancellation and two specialized pressure duals")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_sector88(True, parser.parse_args().all_pairs))
