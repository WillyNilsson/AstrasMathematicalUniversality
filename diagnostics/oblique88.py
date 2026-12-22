"""V88 exact oblique controls. Test a word model independently of the Lean recursion."""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from random import Random

if __package__:
    from .fusion88 import det, reduced
    from .line87 import require
else:
    from fusion88 import det, reduced
    from line87 import require


def add(v, key, z):
    if z:
        v[key] = v.get(key, 0) + z
        if not v[key]:
            del v[key]


def redex(d, word):
    return [i for i in range(len(word)-1) if word[i:i+2] == (0, d-1)]


@lru_cache(maxsize=None)
def normal(d, word, side=0):
    """Expand first or last forbidden pair. Both choices must agree."""
    places = redex(d, word)
    if not places:
        return {word: 1}
    i, v = places[side], {}
    for j in range(1, d):
        w = word[:i]+(j, d-1-j)+word[i+2:]
        for r, x in normal(d, w, side).items():
            add(v, r, -x)
    return v


def basis(d, n):
    return [w for w in product(range(d), repeat=n) if not redex(d, w)]


def next_gate(a, d):
    n = len(a)
    out = []
    for r in range(n):
        row = []
        for c in range(n):
            i, j = c-c%d+r%d, r-r%d+c%d
            row.append((-1)**(i+j)*det([v[:j]+v[j+1:] for v in a[:i]+a[i+1:]]))
        out.append(row)
    return out


def relation(d, w):
    return {u+(d-1-k,): z for k in range(d) for u, z in normal(d, w+(k,)).items()}


def chain(a, p, d, depth):
    q = len(a)//d
    # Store every column by horizontal letter and normal vertical word.
    s = {(j, ()): {(j, ()): 1} for j in range(q)}
    prev, scalar = None, None
    for m in range(1, depth+1):
        require(det(a) % p == 1 and reduced(a, p), "integral gate is a unit at p")

        def tag(j, k):
            return j*d + (k if m % 2 else d-1-k)

        def column(j, w):
            v = {}
            for h, r in product(range(q), range(d)):
                y = a[tag(h, r)][tag(j, w[-1])]
                for (i, u), x in s[h, w[:-1]].items():
                    add(v, (i, u+(r,)), x*y)
            return v

        def project(v):
            out = {}
            for (i, w), x in v.items():
                for u, y in normal(d, w).items():
                    add(out, (i, u), x*y)
            return out

        cur = {(j, w): project(column(j, w)) for j in range(q) for w in basis(d, m)}
        for key, col in cur.items():
            require({i: x % p for i, x in col.items() if x % p} == {key: 1},
                    "entire induced gate reduces to identity")
        if m > 1:
            for j, w in prev:
                got, expected = {}, {}
                for t, y in relation(d, w).items():
                    for row, x in column(j, t).items():
                        add(got, row, x*y)
                for (i, u), x in prev[j, w].items():
                    for t, y in relation(d, u).items():
                        add(expected, (i, t), scalar*x*y)
                require(got == expected and not project(got), "common relation and its action")
        if m < depth:
            prev, s, scalar, a = s, cur, det(a), next_gate(a, d)


def finite_test(d, length):
    r = [1, d]
    for _ in range(1, length):
        r.append(d*r[-1]-r[-2])
    require(all(x < y for x, y in zip(r, r[1:])), "dimension grows")
    # Backwards from h_N=0, h_{N-1}=1 and zero defect elsewhere.
    h = r[:length][::-1]+[0]
    alpha = Fraction(r[-3], d*r[-2])
    require(all(d*h[i] == h[i-1]+h[i+1] for i in range(1, length)), "harmonic")
    require(h[1] == d*alpha*h[0] and 0 < alpha < Fraction(1, d), "finite share")
    # General defect identity, one shock at a time.
    for i in range(1, length):
        u = [0]*i+[1]
        while len(u) < length:
            u.append(d*u[-1]-u[-2])
        require(u[-1] == r[length-1-i], "coefficient after a shock at i")
    if d == 2:
        require(alpha == Fraction(length-1, 2*length), "binary share")


def check_oblique88(verbose=False, full=False):
    rng, counts = Random(88032), Counter()
    for d, length in ((2, 10), (3, 7), (4, 6), (5, 5)):
        r = [1, d]
        for m in range(2, (length if full else 3)+1):
            r.append(d*r[-1]-r[-2])
            require(len(basis(d, m)) == r[-1], "word dimension")
            for w in product(range(d), repeat=m):
                z = normal(d, w)
                require(z == normal(d, w, -1), "choice of reduction step")
                require(all(not redex(d, u) for u in z), "normal support")
                counts["word"] += 1
    for d, length in product(range(2, 22 if full else 6), range(2, 41 if full else 6)):
        finite_test(d, length)
        counts["depth"] += 1
    for d in (2, 3):
        for p in (2, 3, 5):
            for _ in range(5 if full else 1):
                a = [[int(i == j)+p*rng.randrange(-2, 3) for j in range(2*d)]
                     for i in range(2*d)]
                chain(a, p, d, (6 if d == 2 else 4) if full else 3)
                counts["tower"] += 1
    # A wrong choice of vertical pairing already fails on a diagonal gate.
    a = [[(i+1)*int(i == j) for j in range(6)] for i in range(6)]
    b = next_gate(a, 3)
    require(a[0][0]*b[0][0] == det(a) != a[0][0]*b[1][1], "wrong common vector")
    counts["negative"] += 1
    if verbose:
        print(counts)
    return dict(id="NUM-OBLIQUE-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 two normal reductions, finite-depth coefficients, common "
                            "triangular blocks for binary and ternary vertical gates")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_oblique88(True, parser.parse_args().all_pairs))
