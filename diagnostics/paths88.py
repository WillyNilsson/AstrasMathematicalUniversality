"""V88, long chains, sparse observer lists and the endpoint obstruction.

All denominators, ranks and entropy decisions are exact. A floating estimate
only initializes a loop whose integer inequalities determine each root.
"""

from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product, combinations
from math import prod
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


# As in seam87.upper_bound, with exponent 9/13 for the new objective.
def upper_bound():
    """Cover the sorted probability triangle with certified tangent bounds."""
    scale = 10**11

    @lru_cache(maxsize=None)
    def power(k, den, a, b):
        # Return ceil(scale * (k/den) ** (a/b)).
        t = int(scale * (k/den)**(a/b))
        target, factor = k**a * scale**b, den**a
        while t**b * factor < target:
            t += 1
        while t > 0 and (t-1)**b * factor >= target:
            t -= 1
        return t

    cutoff = 4*(power(86319243, 10**8, 13, 4)-1)

    def test(vertices, den):
        # Three positive barycentre entries have common denominator 3*den.
        g = [sum(column) for column in zip(*vertices)]
        require(min(g) > 0 and sum(g) == 3*den, "barycentre")
        b = [power(i, 3*den, 9, 13) for i in g]
        for vertex in vertices:
            u, v, w = [
                -(-(a*(4*l+27*r)) // (13*l))
                for l, a, r in zip(g, b, vertex)
            ]
            if sum(power(k, scale, 13, 4) for k in (u+v, v+w, u+w)) > cutoff:
                return False
        return True

    def add(a, b):
        return tuple(x+y for x, y in zip(a, b))

    def visit(a, b, c, den, depth):
        if test((a, b, c), den):
            return 1, depth
        require(depth < 20, (a, b, c, den))
        u, v, w = add(a, b), add(b, c), add(c, a)
        sub = ((add(a, a), u, w), (u, add(b, b), v), (w, v, add(c, c)), (u, v, w))
        counts = [visit(*t, 2*den, depth+1) for t in sub]
        return 1+sum(k for k, _ in counts), max(d for _, d in counts)

    count, depth = visit((6, 0, 0), (3, 3, 0), (2, 2, 2), 6, 0)
    power.cache_clear()
    require(86319243**13 * 123677**9 < (10**8)**13 * (10**5)**9, "threshold")
    return count, depth


def feasible_entropy():
    a, b, c, d = 4039, 2227, 424, 147
    n = a+2*b+2*c+d
    pair = prod(v**v for v in (a, b, b, c, c, d))
    marginal = prod(v**v for v in (a+b, b+c, c+d))
    require(n == 9488 and n**n > 4**n * pair, "H > log 4")
    require((10**6*n)**n * pair < 1236771**n * marginal**2, "exp(I) < 1.236771")
    return 2


def planes(n):
    # Over F2 the three nonzero elements of a two-plane are i, j and i+j.
    for i, j in combinations(range(1, 1 << n), 2):
        if i ^ j > j:
            yield i, j


def flags(n, dim, graph):
    # Test the necessary flag from chain.md. Z is a test space of dimension dim.
    # A and B span D and the nonzero columns of Q are read from the two basis rows.
    mask = (1 << dim) - 1
    total = first = both = 0
    q_supports = [tuple(s for s in range(n) if (a | b) >> s & 1)
                  for a, b in planes(n)]
    for a, b in planes(n * dim):
        rows = [((a >> (r*dim)) & mask, (b >> (r*dim)) & mask) for r in range(n)]
        active = [r for r, pair in enumerate(rows) if any(pair)]
        lines = all(i == j or i == 0 or j == 0 for i, j in rows)
        for cols in q_supports:
            total += 1
            if all((r, s) in graph for r in active for s in cols):
                first += 1
                both += int(lines)
    return total, first, both


def weighted_rectangles(extended):
    # Degree weights with sum M. Both non-integral and over-cap row masses occur.
    total = 0
    for n, maximum in enumerate((3, 10, 35, 116) if extended else (3, 10), 1):
        m, size = 2**n, 3**n
        labels = list(product(range(3), repeat=n))
        rng = Random(88000+n)
        edges = [(i, j) for i in range(size) for j in range(size)
                 if all(x != y for x, y in zip(labels[i], labels[j]))]
        for _ in range(500 if extended else 80):
            denom = rng.randint(1, 9)
            x = Counter(rng.randrange(size) for _ in range(m*denom))
            y = Counter(i for _ in range(denom) for i in rng.sample(range(size), m))
            loss = sum(max(0, v-denom) for v in x.values())
            weight = sum(x[i]*y[j] for i, j in edges)
            require(weight <= maximum*denom**2 + m*denom*loss, "rectangle excess")
            total += 1
    return total


def entropy_tests(extended):
    # exp(len(population)*H) is rational even when the probabilities are unequal.
    alphabet = [(x, y) for x, y in product(range(3), repeat=2) if x != y]
    rng = Random(88190)
    checked = 0
    for t in (1, 2, 3, 5):
        for trial in range(96 if extended else 14):
            count = rng.randint(1, min(6**t, 16))
            words = rng.sample(list(product(alphabet, repeat=t)), count)
            levels = rng.randint(1, 6)
            samples = []
            for word in words:
                if trial % 4:
                    states = [rng.sample(alphabet, levels) for _ in range(t+1)]
                else:
                    # A zero-list-cost example with L=3, using a moving row label.
                    levels = 3
                    states = [[(i, (i+1) % 3) for i in range(3)]]
                    for r, s in word:
                        states.append([((r-x) % 3, (s-x) % 3) for x, _ in states[-1]])
                for layer in states:
                    require(len(set(layer)) == levels, "paths collide")
                samples.extend((path, word) for path in zip(*states))
            k = len(samples)

            def height(*args):
                histogram = Counter(zip(*args))
                return Fraction(k**k, prod(c**c for c in histogram.values()))

            def cond(outputs, known):
                return height(*outputs, *known) / height(*known)

            js = hs = ls = Fraction(1)
            for i in range(t):
                left = [path[i] for path, _ in samples]
                right = [path[i+1] for path, _ in samples]
                x = [a[0] for a in left]
                v = [b[1] for b in right]
                r = [word[i][0] for _, word in samples]
                s = [word[i][1] for _, word in samples]
                joint = cond((r, s), (x, v))
                hs *= joint
                js *= cond((r,), (x, v))*cond((s,), (x, v))/joint
                ls *= cond((r,), (x, right))*cond((s,), (left, v))
            if trial % 4 == 0:
                require(ls == 1, "deterministic join")
            # Equations (2) and (3), using actual list entropies for the stronger tests.
            require(js * (levels*count)**k <= 6**((t+1)*k)*ls, "mutual information")
            left = (6*levels)**((t-1)*k)*count**(2*k)*js
            right = 3**(2*t*k)*hs*ls*6**(2*t*k)
            require(left <= right, "conditional entropy")
            checked += 1
    return checked


def check_paths88(verbose=False, extended=False):
    edges = {(i, j) for i, j in product(range(3), repeat=2) if i != j}
    positive = {(i, j) for i, j in product(range(4), repeat=2) if i // 2 == j // 2}
    no = flags(3, 3 if extended else 2, edges)
    yes = flags(4, 2, positive)
    require(no[1] > 0 and no[2] == 0 and yes[2] > 0, "flags and coset control")
    triangles, depth = upper_bound()
    require((triangles, depth) == (3881, 11), "triangle partition")
    counts = dict(flags=no[0], control=yes[0], triangles=triangles,
                  entropy=feasible_entropy(), rectangles=weighted_rectangles(extended),
                  paths=entropy_tests(extended))
    if verbose:
        print(counts, "flags (tested, support, support and lines)", no, yes)
    return dict(id="NUM-PATHS-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 chain flags, rectangle excess, entropy budgets and list-size bounds")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_paths88(True, parser.parse_args().all_pairs))
