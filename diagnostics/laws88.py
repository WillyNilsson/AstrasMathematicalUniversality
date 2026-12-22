"""V88, exact controls for the labelled argument retaining a law."""

from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def internal_shifts(q, side, radix, words, rng):
    """Condition on arbitrary exterior shifts and an arbitrary full coordinate.

    One label occurs on every leg. The first occurrences at internal nodes
    are the fresh shifts. A prescribed selector can depend on all later
    occurrences there, with unrelated data at each repeated occurrence.
    """
    nodes = list(product(range(1, side+1), repeat=q))
    where = {r: i for i, r in enumerate(nodes)}
    size = radix**words
    digits = list(product(range(radix), repeat=words))

    def translated(r, i):
        # The copy at r-e_i has its first occurrence at r-e_i+e_0.
        return tuple(x-int(j == i)+int(j == 0) for j, x in enumerate(r))

    def value(r):
        return sum(i*x for i, x in enumerate(r))

    tables = []
    for r in nodes:
        parents = [translated(r, i) for i in range(1, q)]
        require(all(p not in where or value(p) < value(r) for p in parents),
                "conditional order")
        ids = [where.get(p, -1) for p in parents]
        # With exterior shifts fixed their values can be included in the offsets.
        offsets = [rng.choice(digits) for _ in range(q)]
        selector = [rng.randrange(size) for _ in range(size**(q-1))]

        def shifted(k, x):
            num = 0
            for z, h in zip(offsets[k], digits[x]):
                num = num*radix+(z+h) % radix
            return num

        targets = []
        for v in product(range(size), repeat=q-1):
            arg = 0
            for k, x in enumerate(v, start=1):
                arg = arg*size+shifted(k, x)
            targets.append(selector[arg])
        tables.append((ids, targets, [shifted(0, i) for i in range(size)]))

    def hits(i, shifts):
        ids, selector, second = tables[i]
        arg = 0
        for p in ids:
            arg = arg*size+(shifts[p] if p >= 0 else 0)
        return second[shifts[i]] == selector[arg]

    accepted = 0
    for shifts in product(range(size), repeat=len(nodes)):
        if all(hits(i, shifts) for i in range(len(nodes))):
            accepted += 1
    require(accepted == 1, "joint acceptance probability equals size^(-B)")


def bad_shift(size):
    # Two distinct fresh labels have to hit two prescribed singleton values.
    independent = sum(x == 0 and y == 0 for x, y in product(range(size), repeat=2))
    joint = sum(x == 0 for x in range(size))
    require(F(joint, size) > F(independent, size**2), "reusing a shift is invalid")


def grouped_words(m, copies, threshold):
    """Check many/few words and the count per translate against enumeration."""
    counts = Counter()
    for word in product((0, 1), repeat=m*copies):
        if sum(word) >= threshold:
            counts[tuple(sum(word[i*copies:(i+1)*copies]) for i in range(m))] += 1
    expected = sum(comb(m*copies, i) for i in range(threshold, m*copies+1))
    require(sum(counts.values()) == expected, "ordered word count")
    for group, n in counts.items():
        factor = 1
        for i in group:
            factor *= comb(copies, i)
        require(n == factor, "independent groups at the translates")
    require(len(counts) <= (copies+1)**m, "fixed number of translates")


def clipped(depth, count, rng):
    """Exact algebra of the two branches in (7), in common log units."""
    lam = F(rng.randrange(1, 21), rng.randrange(1, 20))
    h, delta, c = F(40), F(5, 3), rng.randrange(1, 8)
    t, n, eta = F(depth), F(count), F(1, 31)
    width = F(rng.randrange(8), 3)
    losses = [F(rng.randint(0, 50)*depth, i+1) for i in range(5)]
    weights = [F(i, 15) for i in range(1, 6)]
    x = n*(h-eta)
    total = 0
    required = 0
    for w, loss in zip(weights, losses):
        p_true = n*(t*h-lam*loss)
        p_sub = n*(t*(h-delta)+lam*c)
        p_kept = max(p_true, p_sub)+t*width
        lower = (t*(x-width)-p_kept)/(lam*n)
        cap = min(loss, t*delta/lam-c)
        require(lower == cap-t*eta/lam-2*t*width/(lam*n), "samplewise truncation")
        total += lower*w
        required += w*cap
    require(total == required-t*eta/lam-2*t*width/(lam*n), "keep the weights")
    # Taking a cap after the expectation would wrongly strengthen the bound.
    require(F(min(0, 3)+min(10, 3), 2) < min(F(0+10, 2), 3), "cap before averaging")


def check_laws88(verbose=False, full=False):
    rng, counts = Random(88026), Counter()
    specs = [(2, 2, 2, 1), (2, 2, 3, 1), (3, 2, 2, 1),
             (2, 2, 2, 2), (2, 2, 3, 2), (2, 3, 2, 1)]
    for args in (specs if full else specs[:3]):
        for _ in range(32 if full else 2):
            internal_shifts(*args, rng)
            counts["conditional"] += 1
    for size in (range(2, 34) if full else (2, 3)):
        bad_shift(size)
        counts["dependent"] += 1
    for m in range(1, 5 if full else 3):
        for copies in range(1, 4 if full else 3):
            for threshold in range(1, 1+m*copies):
                grouped_words(m, copies, threshold)
                counts["words"] += 1
    for depth in (range(1, 51) if full else (1, 8, 24)):
        for count in (range(1, 25) if full else (1, 19)):
            clipped(depth, count, rng)
            counts["cap"] += 1
    if verbose:
        print(counts)
    return dict(id="NUM-LAWS-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 conditional label shifts, truncation before expectation, "
                            "ordered substitutions and dependent-shift counterexample")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_laws88(True, parser.parse_args().all_pairs))
