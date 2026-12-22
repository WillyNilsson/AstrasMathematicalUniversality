"""Exact coefficient searches and tensor checks for the two slope examples."""

from itertools import combinations, product
from math import prod

if __package__:
    from .line87 import require
else:
    from line87 import require


X, Y = (1, 0), (0, 1)


def cheap_list(m, tags, swapped):
    other = (1, m) if swapped else (m + 1, 1)
    return tuple((m, 1) if t else other for t in tags)


def budget(m, tags, p, swapped):
    a, b = sum(tags), len(tags) - sum(tags)
    return m**max(p-b, 0) * (m if swapped else m+1)**max(p-a, 0)


def detector(m, tags, p, swapped):
    """Polynomial grouped into single and paired factors. Indices can be interlaced."""
    A = [i for i, t in enumerate(tags) if t]
    B = [i for i, t in enumerate(tags) if not t]
    na, nb = max(p-len(B), 0), max(p-len(A), 0)
    k = p-na-nb
    pairs = tuple(zip(A[na:na+k], B[nb:nb+k], strict=True))
    left = A[:na]
    right = B[:nb]
    idle = A[na+k:] + B[nb+k:]
    require(sorted(left+right+idle+[i for pair in pairs for i in pair]) ==
            list(range(len(tags))), "index partition")

    def evaluate(v):
        value = prod(v[i][1] for i in idle)
        for i in left:
            value *= v[i][0] - m*v[i][1]
        for j in right:
            x, y = v[j]
            value *= y-m*x if swapped else x-(m+1)*y
        for i, j in pairs:
            (x, y), (u, w) = v[i], v[j]
            value *= y*w-x*u if swapped else x*w-y*u+y*w
        return value

    return evaluate


def tests(generators, p):
    """With p-1 free inputs, spanning each free input suffices. Smaller sets follow."""
    if p == 0:
        return
    for free in combinations(range(len(generators)), p-1):
        for choices in product((X, Y), repeat=p-1):
            v = list(generators)
            for i, w in zip(free, choices, strict=True):
                v[i] = w
            yield v


def coefficients_search(generators, p, height):
    """Exact feasibility in a finite box. The two halves of the coefficient array
    must have opposite signatures on all constraints. Order the basis with the
    all-Y coefficient first, and take that coefficient positive by a global sign.
    This routine uses no bound formula or factorization of the proposed witness.
    """
    if not height:
        return False
    bits = tuple(product((1, 0), repeat=len(generators)))
    rows = tuple(tuple(prod(v[i][b] for i, b in enumerate(mask)) for mask in bits)
                 for v in tests(generators, p))
    cut = len(bits)//2
    box = range(-height, height+1)

    def signature(values, start):
        return tuple(sum(c*row[start+j] for j, c in enumerate(values)) for row in rows)

    left = {signature(c, 0) for c in product(range(1, height+1), *([box]*(cut-1)))}
    return any(tuple(-a for a in signature(c, cut)) in left
               for c in product(box, repeat=cut))


def exhaustive(extended):
    count = 0
    for n in range(1, 5 if extended else 4):
        for a in range(n+1):
            b = n-a
            tags = (True,)*a+(False,)*b
            for m in range(1, 8 if extended else 4):
                for swapped in (True, False):
                    generators = cheap_list(m, tags, swapped)
                    for p in range(n+1):
                        L = budget(m, tags, p, swapped)
                        # Avoid very large enumerations. Only the box visited is counted.
                        if (2*L+1)**(2**(n-1)) > (7100 if extended else 800):
                            continue
                        require(coefficients_search(generators, p, L),
                                ("missing witness", m, a, b, p, swapped))
                        count += 1
                        if not swapped or b <= max(a, p):
                            require(not coefficients_search(generators, p, L-1),
                                    ("smaller height", m, a, b, p, swapped))
                            count += 1
    # The ratio condition in swap_least cannot just be removed.
    require(coefficients_search(((1, 2), (1, 2)), 1, 1), "reversed majority")
    require(budget(2, (False, False), 1, True) == 2, "wrong predicted failure")
    return count + 2


def factors(extended):
    count = 0
    for n in range(1, 8 if extended else 6):
        for a in range(n+1):
            perm = list(range(0, n, 2)) + list(range(1, n, 2))
            tags = tuple(j < a for j in perm)
            for swapped in (False, True):
                for m in (1, 3, 10**12+39):
                    generators = cheap_list(m, tags, swapped)
                    for p in range(n+1):
                        f = detector(m, tags, p, swapped)
                        L = budget(m, tags, p, swapped)
                        require(f([Y]*n) != 0, ("target", m, n, a, p, swapped))
                        require(max(abs(f(v)) for v in product((X, Y), repeat=n)) == L,
                                ("height", m, n, a, p, swapped))
                        count += 2
                        for v in tests(generators, p):
                            require(f(v) == 0, ("miss", m, n, a, p, swapped, v))
                            count += 1
    return count


def majority(extended):
    """The all-reversed case at p=1 can have a smaller cost than a singleton.
    A witness for M <= n charges M distinct slots with unit coefficients.
    """
    count = 0
    for n in range(2, 13 if extended else 8):
        for m in range(1, n+1):
            def value(v):
                return prod(y for _, y in v) - sum(
                    v[i][0]*prod(w[1] for j, w in enumerate(v) if j != i) for i in range(m))
            require(value([(1, m)]*n) == 0 and value([Y]*n) == 1, "unit witness")
            count += 1
            require(max(abs(value(v)) for v in product((X, Y), repeat=n)) == 1,
                    "coefficient bound")
            count += 1
    return count


def check_slopes88(verbose=False, extended=False):
    counts = {f.__name__: f(extended) for f in (exhaustive, factors, majority)}
    if verbose:
        print(counts)
    return dict(id="NUM-SLOPES-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 integer height searches, paired witnesses and reversed-majority control")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_slopes88(True, parser.parse_args().all_pairs))
