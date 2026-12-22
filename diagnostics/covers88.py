"""V88 homogeneous covers, loss identities and isolation of marked points."""

from collections import Counter
from fractions import Fraction as Q
from math import gcd

if __package__:
    from .line87 import require
    from .paired88 import mul, times, rank
    from .marked88 import raw
else:
    from line87 import require
    from paired88 import mul, times, rank
    from marked88 import raw

# None denotes the point at infinity. Coefficients in increasing power of X.
A = (0, 1, None)
B = (2, -1, Q(1, 2))
TAIL = ([1, 0, -2, 0, 1], [1, 0, 2, 0, 1])


def lin(a, x, b, y):
    return [a*u+b*v for u, v in zip(x, y, strict=True)]


def compose(outer, inner):
    def subst(F):
        d = len(F)-1
        val = [0]*(d*(len(inner[0])-1)+1)
        for j, c in enumerate(F):
            if c:
                term = times((inner[0], j), (inner[1], d-j))
                val = lin(1, val, c, term)
        return val
    return tuple(map(subst, outer))


def trim(F):
    x = list(map(Q, F))
    while x and not x[-1]:
        x.pop()
    return x


def remainder(F, G):
    f = trim(F)
    while len(f) >= len(G):
        k = f[-1]/G[-1]
        f = trim(lin(1, f, -k, [0]*(len(f)-len(G))+G))
    return f


def common(F, G):
    # Degree of common divisor with multiplicity, including infinity.
    a, b = trim(F), trim(G)
    require(a and b, "two nonzero forms")
    inf = min(len(F)-len(a), len(G)-len(b))
    while b:
        a, b = b, remainder(a, b)
    return inf+len(a)-1


def ram(F):
    a = trim(F)
    inf = len(F)-len(a)
    if len(a) < 2:
        return inf-1
    derived = [i*a[i] for i in range(1, len(a))]
    return common(a, derived)+max(0, inf-1)


def order(F, point):
    if point is None:
        return len(F)-len(trim(F))
    g = trim(F)
    m = 0
    while len(g) > 1:
        b = [g[-1]]
        for x in reversed(g[1:-1]):
            b.append(x+point*b[-1])
        if g[0]+point*b[-1]:
            break
        m += 1
        g = list(reversed(b))
    return m


def fibers(f):
    a, b = f
    require(len(a) == len(b) and not common(a, b), "no base point")
    return {t: (b if t is None else lin(1, a, -t, b)) for t in A+B}


def score(f, mass, arch, tally, tight=False):
    poles = fibers(f)
    D = len(f[0])-1
    r = {t: ram(F) for t, F in poles.items()}
    require(sum(r.values()) <= 2*D-2, "ramification budget")
    if tight:
        require(sum(r[t] for t in A) == 2*D-2, "all ramification measured")
    hits = {t: sum(w for x, w in mass.items() if order(F, x))
            for t, F in poles.items()}
    delta = {t: Q(hits[t]+r[t], D) for t in poles}
    k = {t: sum(w*order(F, x) for x, w in arch.items()) for t, F in poles.items()}
    theta = Q(3*k[None]+k[Q(1, 2)], 4*D)
    require(all(0 <= Q(k[t], D) <= delta[t] <= 1 for t in poles), "local cap")
    for tau in (0, 1):
        rho = sum(1-delta[t] for t in A)+tau*sum(1-delta[t] for t in B)
        value = D*((1+3*tau)*(1-theta)-rho)
        require(value <= sum(mass.values())-2, "upper score")
        if tight:
            require(value == sum(mass.values())-2, "signed equality")
        tally["score"] += 1
    return theta


def matrix(tally, limit):
    for p in range(2, limit+1):
        if any(p % r == 0 for r in range(2, p)):
            continue
        for a, c in [(t, 1) for t in range(p)]+[(1, 0)]:
            b = c-a
            for j, (m, s) in enumerate(((a, a+2*b), (b, 2*a+b), (c, b-a)), 1):
                expected = 1 if m % p == 0 else (3 if s % p == 0 else 4)
                require(rank(raw(a, b, 1, j), p) == expected, "rank on projective line")
                tally["rank"] += 1


def isolating(F, G, N, tally):
    require(common(F, G) == ram(F) == 0, "valid selected marks")
    # Keep one product per parameter. Test the projective gcd with all earlier products.
    extras, moving = [], []
    for n in range(N+1, 2*N+1):
        f = lin(3*n, F, 0, G), lin(n, F, 1, G)
        fibers_n = fibers(f)
        require(common(fibers_n[0], F) == len(F)-1, "selected fiber")
        rest = [1]
        for x in A[1:]+B:
            rest = mul(rest, fibers_n[x])
        require(not common(rest, F), "disjoint from selected marks")
        for prior in extras:
            require(not common(prior, rest), "no repeated extra preimage")
            tally["pair"] += 1
        extras.append(rest)
        g = lin(3*n, F, 1, G), lin(n, F, 0, G)
        tab = fibers(g)
        require(common(tab[None], F) == len(F)-1, "infinite contact readout")
        g_half = tab[Q(1, 2)]
        require(all(not common(g_half, p) for p in moving), "archimedean separation")
        moving.append(g_half)
        tally["covers"] += 1


def check_covers88(verbose=False, large=False):
    tally = Counter()
    matrix(tally, 211 if large else 29)
    identity = [0, 1], [1, 0]
    # The affine map (t-1)/2 adds 3 to the preimage of one.
    pre = [-1, 1], [2, 0]
    # Four rational preimages of A for the tail map: -1, 0, 1, infinity.
    for support, f in [((0, 1, -1, None), compose(TAIL, TAIL)),
                       ((-1, 1, 3, None), compose(TAIL, compose(TAIL, pre)))]:
        for i in range(1, 8):
            # Also exercise hypothetical profiles exceeding the empirical budget.
            mass = dict.fromkeys(support, Q(i, 8))
            for z in support:
                arch = {z: Q(i, 8)}
                score(f, mass, arch, tally, tight=True)
                score(identity, mass, arch, tally)
                score(pre, mass, arch, tally)
                score(TAIL, mass, arch, tally)
    for d in range(1, (8 if large else 5)):
        for t in range(-4, 5):
            f = ([t]+[0]*(d-1)+[1], [1]+[0]*d)
            mass = {x: Q(1, 6) for x in A+B}
            for z in A+B:
                score(f, mass, {z: Q(1, 6)}, tally)
        require(not score(([0]*d+[1], [1]+[0]*d), {}, {}, tally),
                "moving-prime birth with no fixed contacts")
    # Selected marks include infinity, an irreducible cubic and a mixed-degree list.
    for F, G in [(identity[0], identity[1]), (identity[1], identity[0]),
                 ([-2, 0, 1], [1, 0, 0]), ([-2, 0, 0, 1], [1, 0, 0, 0]),
                 ([0, -2, 0, 1, 0], [1, 4, 6, 4, 1])]:
        for N in ((1, 3, 5, 12, 24) if large else (1, 3, 5)):
            isolating(F, G, N, tally)
    if verbose:
        print(tally)
    return dict(id="NUM-COVERS-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 ramification, signed degree-scaled discrepancy and "
                            "disjoint recovery fibers for four-by-four readings")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_covers88(True, parser.parse_args().all_pairs))
