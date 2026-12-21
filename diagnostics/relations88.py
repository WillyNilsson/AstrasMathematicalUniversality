"""V88, exact tests for finite relations, integral interpolation and labels.

The polynomial tests are over the integers.  No finite-field division is used.
The tiny end-to-end example uses extra families to test collision recovery.
"""

from collections import Counter
from functools import lru_cache
from itertools import permutations, product
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


# Polynomials in t are tuples in ascending order, with no trailing zeros.
ZERO = ()
ONE = (1,)


def mono(k, sign=1):
    return (0,) * k + (sign,)


def trim(a):
    while a and not a[-1]:
        a.pop()
    return tuple(a)


def add(*polys):
    out = [0] * max(map(len, polys), default=0)
    for poly in polys:
        for i, value in enumerate(poly):
            out[i] += value
    return trim(out)


def mul(*polys):
    out = ONE
    for p in polys:
        if not out or not p:
            return ZERO
        a = [0] * (len(out) + len(p) - 1)
        for i, x in enumerate(out):
            if x:
                for j, y in enumerate(p):
                    if y:
                        a[i + j] += x * y
        out = trim(a)
    return out


def lowest(p):
    return next((i, x) for i, x in enumerate(p) if x)


def vandermonde(colors):
    # Determinant of columns (1,t^i,...,t^(mi)) by the alternating sum.
    expr = []
    for order in permutations(range(len(colors))):
        inv = sum(x > y for j, y in enumerate(order) for x in order[:j])
        expr.append(mono(sum(colors[i] * j for i, j in enumerate(order)), (-1) ** inv))
    return add(*expr)


@lru_cache(maxsize=None)
def chart(q, m):
    bases = [tuple(i for i in range(q) if i != o)[:m + 1] for o in range(q)]
    dets = [vandermonde(b) for b in bases]
    for det in dets:
        require(abs(lowest(det)[1]) == 1, ("determinant", q, m))
    common = mul(*dets)
    rows = {}
    for o, b in enumerate(bases):
        other = mul(*(dets[:o] + dets[o+1:]))
        for i in range(q):
            if i != o:
                rows[o, i] = [(i, common)]
            else:
                rows[o, i] = [
                    (a, mul(other, vandermonde(b[:j] + (i,) + b[j+1:])))
                    for j, a in enumerate(b)
                ]
    return common, rows


def polynomial_checks():
    count = 0
    for q in range(3, 6):
        for m in range(1, q - 1):
            common, rows = chart(q, m)
            for (o, i), expansion in rows.items():
                require(all(j != o for j, _ in expansion), "retained color")
                require(len(expansion) == (m + 1 if i == o else 1), "selector")
                for power in range(m + 1):
                    got = add(*(mul(c, mono(j * power)) for j, c in expansion))
                    require(got == mul(common, mono(i * power)), ("Cramer", q, m, o, i))
                    count += 1
            for mask in range(1 << q):
                if mask.bit_count() > m:
                    continue
                forbidden = [a for a in range(q) if (mask >> a) & 1]
                # Multiply (T - t^a) in Z[t][T], then contract against the vector.
                coeff = [ONE]
                for a in forbidden:
                    coeff = [add(x, mul(y, mono(a, -1)))
                             for x, y in zip([ZERO] + coeff, coeff + [ZERO])]
                for i in range(q):
                    val = add(*(mul(x, mono(i * j)) for j, x in enumerate(coeff)))
                    require(bool(val) == (i not in forbidden), ("column", i, mask))
                    if val:
                        require(abs(lowest(val)[1]) == 1, "unit lowest term")
                    count += 1
    return count


def two_coordinates():
    # Irregular relation, two copies and two labels. The finite illustration
    # stops when every request is covered, independent of the asymptotic cutoff.
    q = r = 4
    cols = ((0, 1), (1, 2), (2, 3), (0, 2, 3))
    edges = [(i, j) for j in range(r) for i in cols[j]]
    words = tuple(product(edges, repeat=2))
    todo = set(product(range(2), words))
    rng = Random(8802)
    common, expansions = chart(q, 2)
    nfamilies = collisions = assigned = 0
    restored = Counter()
    total_power = 2 * (len(common) - 1 + 2 * (q - 1))
    saw_multiterm = False
    while todo:
        nfamilies += 1
        require(nfamilies <= 64, "failed to cover example")
        maps = [[(rng.sample(range(q), q), rng.sample(range(r), r))
                 for _ in range(2)] for _ in range(2)]

        def image(label, word):
            return tuple((px[i], py[j]) for (px, py), (i, j) in zip(maps[label], word))

        images = [{image(lab, w) for w in words} for lab in range(2)]
        collisions += len(images[0] & images[1])

        def evaluate(lab, j, i, position):
            px, py = maps[lab][position]
            allowed = {px[old] for old in cols[py.index(j)]}
            return mul(*(add(mono(i), mono(a, -1)) for a in range(q) if a not in allowed))

        used = set()
        for lab, word in sorted(todo):
            pair = image(lab, word)
            if pair in images[1 - lab]:
                continue
            require(pair not in used, "assigned image repeated within a family")
            used.add(pair)
            todo.remove((lab, word))
            assigned += 1
            # One fixed omission pattern. Sum over every selector term,
            # including cases with omissions in both positions.
            terms = [expansions[o, i] for o, (i, _) in zip((0, 2), pair)]
            saw_multiterm |= all(len(xs) > 1 for xs in terms)
            for out in range(2):
                vec = []
                for branch in product(*terms):
                    vec.append(mul(
                        *(c for _, c in branch),
                        *(evaluate(out, j, b, pos)
                          for pos, ((_, j), (b, _)) in enumerate(zip(pair, branch)))
                    ))
                val = add(*vec)
                ref = mul(common, common, *(evaluate(out, j, i, p)
                                            for p, (i, j) in enumerate(pair)))
                require(val == ref, ("polynomial expansion", lab, word, out))
                if out != lab:
                    require(not val, "other label must vanish")
                    continue
                nu, sign = lowest(val)
                require(abs(sign) == 1 and nu <= total_power, "normalization")
                # Extract the selected coefficient before summing the branches.
                coef = sign * sum(p[nu] if len(p) > nu else 0 for p in vec)
                require(coef == 1, "coefficient extraction")
                original = tuple((px.index(i), py.index(j))
                                 for (px, py), (i, j) in zip(maps[lab], pair))
                restored[lab, original] += coef
    require(saw_multiterm and collisions > 0, "test missed nontrivial cases")
    require(restored == Counter(product(range(2), words)), "exact recovery")
    return nfamilies, collisions, assigned


def classification():
    counts = Counter()
    for q, r in product(range(1, 5), repeat=2):
        for edges in range(1, 1 << (q * r)):
            rows = [((edges >> (i * r)) & ((1 << r) - 1)).bit_count() for i in range(q)]
            if min(rows) == 0 or max(rows) != min(rows):
                continue
            cols = [tuple(i for i in range(q) if (edges >> (i * r + j)) & 1)
                    for j in range(r)]
            if min(map(len, cols)) == 0 or len(set(map(len, cols))) > 1:
                continue
            a, b = len(cols[0]), rows[0]
            e = {(i, j) for j in range(r) for i in cols[j]}
            require(len(e) == q * b == r * a, "degree count")
            if len(e) == q * r:
                require(e == set(product(range(q), range(r))), "complete product")
                counts["complete"] += 1
            elif a == 1 or b == 1:
                # Orient the unique-neighbor side as the second coordinate.
                if a == 1:
                    rel, left, right, degree = e, q, r, b
                else:
                    rel, left, right, degree = {(j, i) for i, j in e}, r, q, a
                renaming = {}
                for i in range(left):
                    for k, j in enumerate(sorted(y for x, y in rel if x == i)):
                        renaming[j] = (i, k)
                require(len(renaming) == right, "all columns")
                actual = {(renaming[j], i, renaming[j]) for i, j in rel}
                expect = {((i, k), i, (i, k)) for i, k in product(range(left), range(degree))}
                require(actual == expect, "shared label times wire")
                counts["degree one"] += 1
            else:
                require(2 <= a < q and 2 <= b < r, "strict hypotheses on either side")
                counts["both degrees at least two"] += 1
    return dict(counts)


def check_relations88(verbose=False):
    poly = polynomial_checks()
    families, collisions, requests = two_coordinates()
    counts = classification()
    require((poly, families, collisions, requests) == (639, 5, 165, 162),
            "recheck the irregular example and counts")
    require(counts == {"complete": 16, "degree one": 44, "both degrees at least two": 120},
            "biregular family count")
    if verbose:
        print(poly, families, collisions, requests, counts)
    return dict(id="NUM-RELATION-088", kind="research", status="passed",
                cases_checked=poly + requests + sum(counts.values()),
                description="V88 arbitrary relations, shifted columns, Cramer expansion and recovery")


if __name__ == "__main__":
    print(check_relations88(True))
