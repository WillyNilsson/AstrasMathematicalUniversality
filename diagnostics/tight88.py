"""V88 integral row presentations with simultaneous scalar Gram matrices."""

from collections import Counter
from math import gcd
from random import Random

if __package__:
    from .line87 import require
    from .match88 import weights
else:
    from line87 import require
    from match88 import weights


def rotated(x):
    """Integer basis coordinates. Ordered pairs include both signs and zero."""
    for i, a in enumerate(x):
        for j, b in enumerate(x):
            z = [0]*len(x)
            z[j] += a
            z[i] -= b
            yield tuple(z)


def multiples(x, values):
    return [tuple(t*a for a in x) for t in values]


def presentation(pool, include, D):
    direct = weights(D)
    deep = [D*j for j in weights(1)]
    for i, x in enumerate(pool):
        keep = i in include
        copies = multiples(x, direct if keep else deep)
        if keep:
            require(tuple(y-z for y, z in zip(copies[2], copies[0])) == x,
                    "the selected row must be recovered by subtraction")
        for _ in range(2):
            for row in copies:
                yield i if keep else None, row
        for y in rotated(x):
            for row in multiples(y, deep):
                yield None, row


def inspect(pool, include, D, tally):
    # The first m rows are D times the coordinate rows. Multiples
    # of D in the integral basis therefore suffice on every other row.
    k = len(pool[0])
    columns = [[0]*k for _ in range(k)]
    rays = Counter()
    count = 0
    recovered = set()
    for i, y in presentation(pool, include, D):
        count += 1
        if i is None:
            require(all(t % D == 0 for t in y), "extra row escaped DL")
        else:
            recovered.add(i)
            require(i in include and any(y == tuple(t*a for a in pool[i])
                                         for t in weights(D)), "extra unit row")
        g = gcd(*y)
        if not g:
            continue
        ray = tuple(t//g for t in y)
        for q in (1, 2, 3):
            rays[ray, q] += g**q
        for a, s in enumerate(y):
            if s:
                for b, t in enumerate(y):
                    columns[a][b] += s*t
    require(count == 12*len(pool)*(2+k*k), "format count")
    require(recovered == include, "missing generators")
    expected = 28*D*D*sum(t*t for row in pool for t in row)
    for a in range(k):
        for b in range(k):
            require(columns[a][b] == (expected if a == b else 0), "integral Gram")
            tally["entries"] += 1
    tally["formats"] += 1
    tally["spans"] += 1
    return rays


def check_tight88(verbose=False, large=False):
    rng = Random(880252)
    tally = Counter()
    for d, m in ((1, 3), (2, 2), (3, 2), (2, 3), (3, 3)):
        for D in ((1, 2, 3, 6, 11, 23, 35, 101) if large else (2, 9)):
            base = [tuple(D*int(j == k) for k in range(d*m)) for j in range(m)]
            pool = base + [tuple(rng.randrange(-7, 8) for _ in range(d*m)) for _ in range(3)]
            common = set(range(m))
            a, b, c = range(m, m+3)
            reference = inspect(pool, common, D, tally)
            for extra in ({a}, {b, c}, {a, b, c}):
                observed = inspect(pool, common | extra, D, tally)
                require(observed == reference, "row rays through degree three")
                tally["ray_lists"] += 1
    # Naive skew supplementation on Gaussian entries, without
    # expanding the integral basis, gives a singular matrix.
    x, y = (1, 1j), (1j, -1)
    require(x[0]*y[1] == x[1]*y[0] and
            x[0].conjugate()*x[1] + y[0].conjugate()*y[1] == 2j, "complex failure")
    tally["complex"] += 1
    if verbose:
        print(dict(tally))
    return dict(id="NUM-TIGHT-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 integral-basis Gram, three moments on each row ray, "
                            "preserved generators and complex failure of naive skew rows")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_tight88(True, parser.parse_args().all_pairs))
