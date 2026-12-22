"""V88 co-located reports. Exact integral lattices, word charges and mixed-characteristic carries."""

from collections import Counter
from itertools import product
from math import comb
from random import Random

if __package__:
    from .line87 import require
    from .alphabet88 import greedy
else:
    from line87 import require
    from alphabet88 import greedy


def words(p, c, data, X):
    # Enumerate multiplicities modulo p. Do not select any basis here.
    opt = {}
    for k in product(range(p), repeat=len(data)):
        x = tuple(sum(a*g[i] for a, (g, _) in zip(k, data)) % p for i in range(len(X[0])))
        top = max((w for a, (_, w) in zip(k, data) if a), default=0)
        t = top if top <= c else c+sum(a*max(w-c, 0) for a, (_, w) in zip(k, data))
        opt[x] = min(opt.get(x, t), t)
    require(len(opt) == len(X), "generating set")
    return opt


def local(p, c):
    # Coordinates in Z[T]/Phi_p(1+T^c), with T a uniformizer.
    e = c*(p-1)
    one = (1,) + (0,)*(e-1)
    zero = (0,)*e

    def shift(a):
        u = [0]+list(a[:-1])
        for i in range(p-1):
            u[c*i] -= a[-1]*comb(p, i+1)
        return tuple(u)

    def mul(a, b):
        v = [0]*e
        for coef in b:
            if coef:
                for i in range(e):
                    v[i] += coef*a[i]
            a = shift(a)
        return tuple(v)

    def power(a, k):
        for _ in range(k):
            a = shift(a)
        return a

    zeta = tuple(a+b for a, b in zip(one, power(one, c)))
    v = [zero]
    for _ in range(p):
        v.append(tuple(a+b for a, b in zip(one, mul(zeta, v[-1]))))
    require(v[-1] == zero and zeta != one, "p-th root")
    return e, one, v, mul, power


def matrix(data, p, X, one, v, mul, power):
    # The unmodified readings, as products of powers. In particular we do
    # not first change their basis to characters or use the word distances.
    out = [[one]*len(X)]
    for g, w in data:
        letter = [power(v[sum(a*b for a, b in zip(g, x)) % p], w) for x in X]
        step = out
        for _ in range(1, p):
            step = [[mul(x, y) for x, y in zip(letter, r)] for r in step]
            out = out+step
    return out


def pivot_rows(A, p, bound):
    # Integral elimination modulo p^(bound+1), retaining the module.
    n = len(A[0])
    modulus = p**(bound+1)
    fac = [p**j for j in range(bound+2)]
    basis = []
    cost = 0
    for j in range(n):
        best = bound+1
        for i, row in enumerate(A):
            if row[j]:
                k = 0
                while k < best and row[j] % fac[k+1] == 0:
                    k += 1
                if k < best:
                    best, pos = k, i
                    if k == 0:
                        break
        require(best <= bound, "lost a pivot")
        cost += best
        u = A.pop(pos)
        inv = pow(u[j]//fac[best], -1, modulus)
        u = [x*inv % modulus for x in u]
        basis.append(u)
        for i, row in enumerate(A):
            b = row[j]//fac[best]
            if b:
                A[i] = [(x-b*y) % modulus for x, y in zip(row, u)]
    require(cost <= bound and not any(map(any, A)), "determinant precision")

    def contains(r):
        for j, b in enumerate(basis):
            if r[j] % b[j]:
                return False
            t = r[j]//b[j]
            r = [(x-t*y) % modulus for x, y in zip(r, b)]
        return not any(r)
    return cost, contains


def experiment(p, c, data, counts):
    X = list(product(range(p), repeat=len(data[0][0])))
    n = len(X)
    e, one, v, mul, power = local(p, c)
    B = [data[i] for i in greedy([g for g, _ in data], [-w for _, w in data], p)]
    cap = n*(p-1)*sum(w for _, w in B)//2
    table = matrix(data, p, X, one, v, mul, power)
    flat = lambda row, j: [a for x in row for a in power(x, j)]
    actual, contains = pivot_rows([flat(r, j) for r in table for j in range(e)], p, cap)
    opt = words(p, c, data, X)
    raw = words(p, c, B, X)
    at_floor = n*(p-1)*sum(min(c, w) for _, w in B)//2
    require(at_floor+sum(max(0, t-c) for t in opt.values()) == actual, "index")
    require((actual == cap) == all(raw[g] <= w for g, w in data), "basis criterion")
    require(cap-actual == sum(max(raw[x]-c, 0)-max(opt[x]-c, 0) for x in X),
            "average excess")
    counts["index"] += 3
    for x, y in product(X, repeat=2):
        add = tuple((a+b) % p for a, b in zip(x, y))
        require(opt[add] <= max(opt[x], opt[y], opt[x]+opt[y]-c), "composition")
        counts["sum"] += 1
    for x in X:
        row = [v[sum(a*b for a, b in zip(x, y)) % p] for y in X]
        for j in range(opt[x]+2):
            require(contains(flat(row, j)) == (j >= opt[x]), "actual threshold")
            counts["threshold"] += 1


def report_cases(counts, large):
    rng = Random(880039)
    for p, r, c in ((2, 2, 1), (2, 3, 2), (3, 1, 1), (3, 2, 2), (5, 1, 2), (7, 1, 1)):
        std = [tuple(int(i == j) for i in range(r)) for j in range(r)]
        extra = tuple(1 if r > 1 else 2 for _ in range(r))
        for t in range(2*c+2):
            experiment(p, c, [(x, t) for x in std+[extra]], counts)
        for _ in range(19 if large else 4):
            mixed = std+[tuple(rng.randrange(p) for _ in range(r)) for _ in range(2)]
            experiment(p, c, [(x, rng.randrange(3*c+1)) for x in mixed], counts)


def smith2(A, equal):
    # Z_2 or F_2[[T]]. Use a least valuation pivot and fraction-free
    # elimination up to units. At least one unit always multiplies each
    # retained row. All computed pivots are below the precision.
    bits = 64
    mask = (1 << bits)-1

    def times(a, b):
        if not equal:
            return a*b & mask
        v = 0
        while a:
            v ^= b << ((a & -a).bit_length()-1)
            a &= a-1
        return v & mask

    answer = []
    while A:
        k, i, j = min(((x & -x).bit_length()-1, i, j) for i, row in enumerate(A)
                      for j, x in enumerate(row) if x)
        require(k < bits, "precision")
        answer.append(k)
        top = A.pop(i)
        u = top.pop(j) >> k
        for i, row in enumerate(A):
            v = row.pop(j) >> k
            A[i] = [(times(u, x) ^ times(v, y)) if equal else
                    (times(u, x)-times(v, y)) & mask for x, y in zip(row, top)]
    return answer


def carry_case(counts):
    N = 64

    def q(x):
        return sum((x >> (2*i)) & 3 == 3 for i in range(3))

    S = [x for x in range(N) if q(x) % 2 == 0]
    require(len(S) == 36 and sum(q(x)//2 for x in S) % 2 == 1, "carry signal")
    for a in range(N):
        if a.bit_count() < 4:
            require(sum(x & a == a for x in S) % 2 == 0, "test kills low degrees")
            counts["orthogonal"] += 1
    for m in (1, 2, 4, 8):
        def cost(x):
            return 0 if not x else m if x in S else 2*m
        require(all(min(m+cost(x ^ y) for y in S if y) == cost(x)
                    for x in range(1, N)), "distances")
        # Character table and binomial expansion are compared in Z_2.
        original = [[(-1)**((x & y).bit_count()) << cost(x) for y in range(N)]
                    for x in range(N)]
        source = [[int(x & a == a) << (cost(x)+a.bit_count()) for a in range(N)]
                  for x in range(N)]
        direct = smith2(original, False)
        integral = smith2([row[:] for row in source], False)
        residue = smith2(source, True)
        require(direct == integral and sum(integral) == sum(residue), "total determinant")
        for j in range(1, N+1):
            require(sum(integral[:j]) <= sum(residue[:j]), "mixed exponent dominance")
            counts["partial"] += 1
        require(sum(integral[:36]) == 35*m+79, "mixed determinant")
        require(sum(residue[:36]) == 35*m+min(80, 78+m), "residue determinant")
        counts["compression"] += 4
        if m == 2:
            require(sum(1 << (10-v) for v in integral) > sum(1 << (10-v) for v in residue),
                    "actual price")
            example = (integral, residue)
    return example


def carry_signal(p, s):
    P = p**s
    r = 1+2*(P-1)//(p-1)
    # Convolution in raw integer sums, independent of Lucas extraction.
    counts = [1]
    for i in range(r):
        out = [0]*(len(counts)+(p-1)**2)
        for x, y in product(range(p), repeat=2):
            weight = 1 if i+1 < r else pow(x*y, p-2, p)
            for j, z in enumerate(counts):
                out[j+x*y] = (out[j+x*y]+z*weight) % p
        counts = out
    require(sum(counts[::P]) % p == 0, "constant")
    signal = sum(k*u for k, u in enumerate(counts[::P])) % p
    require(signal != 0, "nonzero pairing")
    for t in (0, 1):
        m = sum(z*comb(j+P-1, P*t+P-1) for j, z in enumerate(counts))
        require(m % p == (signal if t else 0), "Lucas selector")


def check_charged88(verbose=False, large=False):
    counts = Counter()
    report_cases(counts, large)
    example = carry_case(counts)
    for p, n in ((2, 7), (3, 4), (5, 3), (7, 2), (11, 1)):
        for s in range(1, (n if large else min(3, n))+1):
            carry_signal(p, s)
            counts["higher"] += 4
    if verbose:
        print(counts)
        for name, lst in zip(("mixed", "equal"), example):
            print(name, sorted(Counter(lst).items()), "sum 36", sum(lst[:36]),
                  "sum all", sum(lst), "price numerator / 1024", sum(1 << (10-v) for v in lst))
    return dict(id="NUM-CHARGED-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 charged reports, cyclotomic lattices, directed word costs, "
                            "higher carry separators and mixed versus equal characteristic")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_charged88(True, parser.parse_args().all_pairs))
