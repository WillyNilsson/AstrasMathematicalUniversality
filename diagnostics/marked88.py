"""V88 three cuts of the same four-leg tensor, with all maximal minors tracked."""

from collections import Counter
from itertools import combinations, product
from math import comb, exp, fsum, gcd, isclose, log, log1p, prod, sqrt

if __package__:
    from .line87 import require
    from .valued88 import order, valuations
else:
    from line87 import require
    from valued88 import order, valuations


def diagonal(a):
    # Integral unimodular row and column operations. A divisibility
    # chain is not needed. Take the gcd of minor products afterwards.
    a = [list(row) for row in a]
    entries = []
    while a:
        pivot = min(((abs(x), i, j) for i, row in enumerate(a)
                     for j, x in enumerate(row) if x), default=None)
        if pivot is None:
            break
        _, i, j = pivot
        a[0], a[i] = a[i], a[0]
        for row in a:
            row[0], row[j] = row[j], row[0]
        while True:
            for i, row in enumerate(a[1:], 1):
                q = row[0]//a[0][0]
                if q:
                    a[i] = [x-q*y for x, y in zip(row, a[0])]
                if a[i][0]:
                    a[0], a[i] = a[i], a[0]
                    break
            else:
                if any(a[0][1:]):
                    a = [list(r) for r in zip(*a)]
                    continue
                break
        entries.append(abs(a[0][0]))
        a = [r[1:] for r in a[1:]]
    return entries


def raw(a, b, m, side):
    n = 2*m
    v = [(1, 0), (0, 1), (1, 1), (b, a+b)]
    choices = list(combinations(range(n), m))
    words = list(product(choices, repeat=2))
    t = [[0]*len(words) for _ in words]
    rest = [j for j in (1, 2, 3) if j != side]
    for i, left in enumerate(words):
        for j, right in enumerate(words):
            sets = {0: left[0], side: left[1], rest[0]: right[0], rest[1]: right[1]}
            value = 1
            for z in range(n):
                pair = [s for s in range(4) if z in sets[s]]
                if len(pair) != 2:
                    value = 0
                    break
                (x, y), (u, w) = [v[r] for r in pair]
                value *= x*w-y*u
            if value:
                lex = [z for s in range(4) for z in sets[s]]
                inv = sum(x > y for k, y in enumerate(lex) for x in lex[:k])
                t[i][j] = (-1)**inv*value
    return t


def blocks(x, y, m):
    # The remaining single-occupancy colors have even count 2s.
    M = abs(y-x)
    ans = Counter()
    for s in range(m+1):
        h = m-s
        num = comb(2*m, h)*comb(2*m-h, h)
        words = [set(i) for i in combinations(range(2*s), s)]
        a = [[x**(s-len(i & j))*y**len(i & j) for j in words] for i in words]
        for d in diagonal(a):
            ans[M**h*d] += num
    return ans


def cost(t, p):
    return sorted(order(b, p) for b in t.elements())


def statistics(A):
    r = sum(A.values())
    g1 = gcd(*A)
    g2 = gcd(*(a*b for a, b in combinations(A, 2)),
             *(a*a for a in A if A[a] >= 2))
    return r, g1, g2, prod(d**n for d, n in A.items())


def measure(x, y, m, t, count, raw_matrix=None):
    M = abs(x-y)
    n = 2*m
    R, unit, G, gamma = statistics(t)
    require(unit == 1 and G == M, "first and second determinantal divisors")
    require(R*(m+1) >= comb(n, m)**2, "independent alternating vectors")
    count["divisors"] += 2
    if raw_matrix is not None:
        require(statistics(Counter(diagonal(raw_matrix))) == (R, unit, G, gamma), "full matrix")
        count["matrix"] += 1
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23):
        values = cost(t, p)
        if raw_matrix is not None:
            require(valuations(raw_matrix, p) == values, "direct orders vs color blocks")
            count["smith"] += 1
        rp = values.count(0)
        require((rp == 1) == (M % p == 0), "rank-one test")
        if M % p:
            require(rp*(m+1) >= comb(n, m)**2, "rank survives at good primes")
            require(log(R/rp) <= (1+log(m+1))*sum(values)/R+1.e-12, "weighted rank")
        count["ranks"] += 1
    D = sqrt(n*log(4**n/R))/2
    # No enumeration of unlisted primes: the product over all of them
    # is bounded at once by the exact gcd of maximal minors.
    good = gamma
    while (d := gcd(good, M)) > 1:
        good //= d
    z = log(gamma)/R
    if x < 0:
        U = 0.
    else:
        U = log((sqrt(x)+sqrt(y))**2/M)
    require((m-D)*log(M)-1.e-10 <= z <= m*log(M)+D*U+1.e-10, "height interval")
    require(log(good)/R <= D*(log(M)+U)+1.e-10, "aggregated outside budget")
    count["height"] += 2
    return R, G, gamma


def mark(M, p, d):
    k = order(M, p)
    return log(p)*(log(2)-log1p(exp(-k/(2*d))))


def check_marked88(verbose=False, large=False):
    count = Counter()
    ex = []
    small_primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)
    for c in range(2, 18 if large else 10):
        for a in range(1, c//2+1):
            b = c-a
            if gcd(a, b) > 1:
                continue
            for side, (x, y) in enumerate(((b, c), (a, c), (-a, b)), 1):
                for m in range(1, 4 if large else 3):
                    mat = raw(a, b, m, side) if m <= 2 else None
                    t = blocks(x, y, m)
                    values = measure(x, y, m, t, count, mat)
                    if c == 3 and side == 1 and m == 1:
                        require(values == (4, 1, 5), "the extra prime 5")
                        require(cost(t, 5) == [0, 0, 0, 1], "rank three at five")
                        count["extra"] += 2
                    if a == 1 and c == 3:
                        ex.append((side, m, values[0], values[1], cost(t, 5).count(0)))
            # The list of primes here covers every c in this suite.
            for M in (a, b, c, a*b*c):
                primes = [p for p in small_primes if M % p == 0]
                require(prod(p**order(M, p) for p in primes) == M, "complete test primes")
                tiny = fsum(mark(M, p, .01) for p in primes)/log(2)
                require(isclose(tiny, log(prod(primes)), abs_tol=1.e-12, rel_tol=0.),
                        "radical endpoint")
                for d in (.5, 1., 10., 1000.):
                    left = 4*d*fsum(mark(M, p, d) for p in primes)
                    diff = log(M)-left
                    budget = fsum(order(M, p)**2*log(p) for p in primes)/(8*d)
                    require(-2.e-11 <= diff <= budget+2.e-11, "height endpoint")
                    count["far"] += 1
                count["near"] += 1
    if verbose:
        print(count)
        print(ex)
    return dict(id="NUM-MARKED-088", kind="research", status="passed",
                cases_checked=sum(count.values()),
                description="V88 four-leg tensors for coprime triples, three cuts, "
                            "rank drops, all-prime tail estimates and two scale limits")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_marked88(True, parser.parse_args().all_pairs))
