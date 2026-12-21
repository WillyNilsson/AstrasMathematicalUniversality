"""V87, local information, the cost of binary reports and incidence designs.

Enumeration and matrix checks use integers and fractions. A supplementary
entropy difference check uses 80 decimal digits with 1e-60 tolerance.
"""

from collections import Counter, defaultdict
from decimal import Decimal, localcontext
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, lcm

if __package__:
    from .line87 import require
else:
    from line87 import require


def mean(p, r):
    return sum(a*b for a, b in zip(p, r))


def squared(p, r):
    return mean(p, [x*x for x in r])


def average_report(p, score, mask):
    yes = [(mask >> i) & 1 for i in range(len(p))]
    alpha = mean(p, yes)
    above = mean(p, [a*x for a, x in zip(yes, score)])
    return [above/alpha if a else -above/(1-alpha) for a in yes]


def decimal(t):
    return Decimal(t.numerator)/t.denominator


def binary_entropy(t):
    return -(t*t.ln()+(1-t)*(1-t).ln())


def difference(p, z, mask, proj):
    yes = [mask >> i & 1 for i in range(len(p))]
    a = mean(p, yes)
    slope = mean(p, [t*x for t, x in zip(yes, z)])
    target = squared(p, proj)
    step = F(1, 3)/(1+max(map(abs, z)))
    h = step * max(map(abs, proj))
    bound = target * (1 + h*h/(6*(1-h*h)))
    with localcontext() as ctx:
        ctx.prec = 80
        base = binary_entropy(decimal(a))
        plus = binary_entropy(decimal(a+step*slope))
        minus = binary_entropy(decimal(a-step*slope))
        result = (2*base-plus-minus)/(decimal(step)**2)
        tol = Decimal("1e-60")
        require(decimal(target)-tol <= result <= decimal(bound)+tol, (p, mask, result))


def score_checks(end):
    checks = 0
    for n in range(3, end+1):
        for raw in ([1]*n, list(range(1, n+1)), [2**i for i in range(n)]):
            p = [F(a, sum(raw)) for a in raw]
            for k in range(n):
                z = [F(i == k)-p[k] for i in range(n)]
                require(mean(p, z) == 0, "centering")
                s = [F(0)]*n
                for i in range(n):
                    proj = average_report(p, z, 1 << i)
                    s = [a+(1-p[i])*b for a, b in zip(s, proj)]
                require(s == z, "singleton reconstruction")
                checks += 1
            r = [(-1)**i * (2*i+1) for i in range(n)]
            z = [t-mean(p, r) for t in r]
            for mask in range(1, (1 << n)-1):
                proj = average_report(p, z, mask)
                difference(p, z, mask, proj)
                checks += 1
    # Two independent fair signs. Fit separately and jointly without normalization.
    p = [F(1, 4)]*4
    left, right = zip(*product((-1, 1), repeat=2))
    r, u = [a+b for a, b in zip(left, right)], [a-b for a, b in zip(left, right)]
    columns = [(average_report(p, r, mask), average_report(p, u, mask)) for mask in (3, 5)]

    def minimum(terms):
        a = sum(squared(p, v) for v, w in terms)
        b = sum(mean(p, [x*y for x, y in zip(v, w)]) for v, w in terms)
        c = sum(squared(p, w) for v, w in terms)
        return a-b*b/c

    require(sum(minimum([term]) for term in columns) == 0, "separate")
    require(minimum(columns) == squared(p, r) == 2, "shared")
    return checks+2


def independent(p, masks):
    n = len(p)
    require(min(p) > 0 and sum(p) == 1 and len(masks) == n-1, "law")

    def mass(mask):
        return sum(a for i, a in enumerate(p) if mask >> i & 1)

    for x in masks:
        require(mass(x) == F(x.bit_count()-1, n-2), "forced marginal")
    for x, y in combinations(masks, 2):
        require(mass(x & y) == mass(x)*mass(y), "orthogonality")
    # Column tests imply the row identities. Check them directly as well.
    for i, j in combinations(range(n), 2):
        t = 1
        for mask in masks:
            a = F(mask.bit_count()-1, n-2)
            t += ((mask >> i & 1)-a)*((mask >> j & 1)-a)/(a*(1-a))
        require(t == 0, "off-diagonal row")
    return len(masks) + 2*comb(n-1, 2)+(n-1)


def star(n):
    a = F(1, n-2)
    return [a*a]+[a*(1-a)]*(n-1), [1+(1 << i) for i in range(1, n)]


def plane(q):
    # Prime q only. Choose the unique representative whose first nonzero is 1.
    pts = [(1, i, j) for i, j in product(range(q), repeat=2)]
    pts += [(0, 1, i) for i in range(q)] + [(0, 0, 1)]
    lines = [
        sum(1 << i for i, y in enumerate(pts) if sum(a*b for a, b in zip(x, y)) % q == 0)
        for x in pts
    ]
    require(all(line.bit_count() == q+1 for line in lines), "line size")
    require(all((x & y).bit_count() == 1 for x, y in combinations(lines, 2)), "intersection")
    p = [F(1, (q+1)**2)]*len(pts) + [F(q, (q+1)**2)]
    return p, lines


def examples(extended):
    checks = 0
    for n in range(4, 17 if extended else 10):
        checks += independent(*star(n))
    for q in ([2, 3, 5] if extended else [2, 3]):
        p, lines = plane(q)
        checks += independent(p, lines)
        m = len(lines)
        require((m+1) != 4 and (q+1)**2 != m+1, "nonuniform control")
    for n in ([4, 8, 16, 32] if extended else [4, 8]):
        masks = [
            sum(1 << i for i in range(n) if (j & i).bit_count() % 2)
            for j in range(1, n)
        ]
        checks += independent([F(1, n)]*n, masks)
    return checks


def enumerate_bases(n, verbose):
    """Match two groups of blocks by their exact weighted pair counts."""
    m, den = n-1, n-2
    masks = [i for i in range(1 << m) if 2 <= i.bit_count() <= m-1]
    require(len(masks) == 2**m-m-2, "orientations")
    factor = lcm(*(i*(den-i) for i in range(1, den)))
    radix = m*factor+1
    codes = []
    for mask in masks:
        b = mask.bit_count()-1
        w = factor//(b*(den-b))
        bits = [mask >> i & mask >> j & 1 for i, j in combinations(range(m), 2)]
        code = sum((t-bits[0])*w*radix**l for l, t in enumerate(bits[1:]))
        codes.append(code)

    # Every family has exactly one sorted split after the first cut blocks.
    cut = m//2
    prefix = defaultdict(list)
    for left in combinations(range(len(masks)-m+cut), cut):
        prefix[sum(codes[i] for i in left)].append(left)
    found = Counter()
    checks = 0
    for right in combinations(range(cut, len(masks)), m-cut):
        for left in prefix.get(-sum(codes[i] for i in right), ()):
            if left[-1] >= right[0]:
                continue
            chosen = [masks[j] for j in left+right]
            p = []
            for i in range(n):
                width = 1
                for mask in chosen:
                    a = F(mask.bit_count()-1, den)
                    width += ((mask >> i & 1)-a)**2/(a*(1-a))
                p.append(1/width)
            checks += independent(p, chosen)
            found[tuple(sorted(p))] += 1
    expected = Counter({tuple(sorted(star(n)[0])): n if n > 4 else 1})
    if n == 8:
        expected[(F(1, 8),)*8] = 30
        expected[tuple(plane(2)[0])] = 240
    require(found == expected, (n, found))
    if verbose:
        print(f"n={n}  {sum(found.values())} labelled solutions from "
              f"{comb(len(masks), m)} families, {len(found)} probability profiles")
    return checks+1


def check_curvature(verbose=False, exhaustive=False):
    counts = {
        "entropy differences, basis tests and refits": score_checks(9 if exhaustive else 6),
        "star, projective and balanced examples": examples(exhaustive),
        "enumeration totals and successful family checks": sum(
            enumerate_bases(n, verbose) for n in range(4, 9 if exhaustive else 8)
        ),
    }
    if verbose:
        for label, k in counts.items():
            print(f"{k:7}  {label}")
    return dict(
        id="NUM-CURVATURE-087",
        kind="research",
        status="passed",
        cases_checked=sum(counts.values()),
        description="V87 second differences, common refits and binary incidence designs",
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true", help="Extend through eight states")
    print(check_curvature(True, parser.parse_args().all_pairs))
