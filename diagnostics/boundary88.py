"""V88 sharp thresholds for a single linear join. All checks use integers."""

from itertools import product, combinations

if __package__:
    from .line87 import require
else:
    from line87 import require


def sub(x, y):
    return tuple((i - j) % 3 for i, j in zip(x, y))


def add(x, y):
    return tuple((i + j) % 3 for i, j in zip(x, y))


def shift(h, j, step=1):
    return h[:j] + ((h[j] + step) % 3,) + h[j+1:]


def sigma(h, step):
    return shift(h, (sum(h[:3]) - (step < 0)) % 3, step)


def neighbours(h, words):
    return {r for r in words if all(i != j for i, j in zip(h, r))}


def construct(n, levels):
    group = list(product(range(3), repeat=n))
    diff = list(product((1, 2), repeat=n))
    size = len(diff)
    if levels == 2:
        def perm(h, j):
            return sigma(h, 1) if j else h

        def inverse(s, j):
            return sigma(s, -1) if j else s

        def shade(r, h):
            i = sum(h[:3]) % 3
            d = sub(r, h)
            key = tuple(d[j % 3] for j in (i, i+1, i-1))
            require(key in {(1, 1, 1), (2, 2, 1), (0, 2, 2), (2, 1, 2),
                            (2, 1, 1), (2, 2, 2), (1, 2, 1), (0, 2, 1)}, "bad prefix")
            return int(key in {(2, 1, 1), (2, 2, 2), (1, 2, 1), (0, 2, 1)})

        chi = {d: d[0] - 1 for d in diff}
        full = {h: neighbours(h, group) for h in group}
        targets = {s: full[s] & (full[sigma(s, -1)] | full[sigma(s, 1)]) for s in group}
        degree = 3 * size // 4
    else:
        def perm(h, j):
            return shift(h, 0, j)

        def inverse(s, j):
            return shift(s, 0, -j)

        def shade(r, h):
            return (r[0] + h[0]) % 3

        chi = {d: i % 3 for i, d in enumerate(diff)}
        targets = {}
        for h in group:
            tails = sorted(neighbours(h[1:], list(product(range(3), repeat=n-1))))
            targets[h] = {(i,) + row for row in tails[:size // 3]
                          for i in range(3) if i != h[0]}
        degree = 2 * (size // 3)
    require(all(len(cols) == degree for cols in targets.values()), "wrong degree")
    require(all(0 not in sub(r, s) for s in group for r in targets[s]), "non-edge")
    f, p = {}, {}
    for h in group:
        use = set().union(*(targets[perm(h, j)] for j in range(levels)))
        require(len(use) == (size // levels) * levels, "row count")
        for j in range(levels):
            require(inverse(perm(h, j), j) == h, "inverse")
            rows = sorted(r for r in use if shade(r, h) == j)
            choices = [d for d in diff if chi[d] == j]
            require(len(rows) == size // levels <= len(choices), "unbalanced assignment")
            for r, d in zip(rows, choices):
                f[h, r], p[h, d] = d, r
    return group, diff, perm, inverse, chi, targets, f, p


def check_tables(n, levels):
    group, diff, perm, inv, chi, targets, f, p = construct(n, levels)
    states = {(x, j) for x in group for j in range(levels)}
    inputs = [(x, add(x, d)) for x in group for d in diff]
    count = 0
    for s, rows in targets.items():
        for r in sorted(rows):
            seen = {}
            for x, y in inputs:
                j = chi[sub(y, x)]
                h = inv(s, j)
                v = sub(h, x)
                u = sub(v, f[h, r])
                # Check the two permitted local functions on the selected input.
                second = perm(add(x, v), chi[sub(y, x)])
                first = p[add(x, v), sub(v, u)]
                require((first, second) == (r, s), "reports")
                after = u, chi[sub(v, u)]
                require(seen.setdefault((x, j), after) == after, "state dependence")
                count += 1
            require(set(seen.values()) == states, "update is not a permutation")
    return count


def rectangles(extended):
    count = 0
    for n in range(1, 5 if extended else 4):
        # Every tuple of columns translates to one containing 0.
        cols = list(product(range(3), repeat=n))
        rows = [neighbours(h, cols) for h in cols]
        m = 2**n
        for ell in (2, 3):
            if ell > m:
                continue
            best = 0
            for other in combinations(rows[1:], ell-1):
                sets = [rows[0], *other]
                deg = sorted((sum(x in s for s in sets) for x in cols), reverse=True)
                best = max(best, sum(deg[:m]))
                count += 1
            require(best == (3*m//2 if ell == 2 else 2*m), "sharp rectangle")
    return count


def span(words):
    # A vector over F_2 is represented by its coordinate bits.
    space = {0}
    for v in words:
        if v not in space:
            space |= {z ^ v for z in space}
    return space


def exceptions(extended):
    # For each dictionary test every coordinate direction, and every second
    # factor vector. Existence of a bad target is exactly the span test below.
    count = hits = 0
    for cols, dim, budget in ([(3, 2, 4), (3, 3, 4)] if extended else [(3, 2, 4)]):
        data = list(product(range(1, 1 << cols), range(1, 1 << dim)))
        simple = {(p, w): sum(w << (i * dim) for i in range(cols) if (p >> i) & 1)
                  for p, w in data}
        for b in range(1, budget+1):
            for entries in combinations(data, b):
                basis = span(simple[t] for t in entries)
                rank = len(span(w for _, w in entries)).bit_length()-1
                exceptional = 0
                for i in range(cols):
                    eligible = span(w for p, w in entries if p == 1 << i)
                    exceptional += any(w not in eligible and (w << (i*dim)) in basis
                                       for w in range(1, 1 << dim))
                require(2 * exceptional <= 3 * (b-rank), "binary rank loss")
                hits += int(0 < 2 * exceptional == 3 * (b-rank))
                count += 1
    require(hits > 0, "missing sharp binary example")
    return count, hits


def check_boundary88(verbose=False, extended=False):
    sizes = [(3, 2), (2, 3), (3, 3)] + ([(4, 2), (4, 3)] if extended else [])
    transitions = {key: check_tables(*key) for key in sizes}
    boxes = rectangles(extended)
    lists, hits = exceptions(extended)
    if verbose:
        print(transitions, "rectangles", boxes, "lists", lists, "sharp cases", hits)
    return dict(id="NUM-BOUNDARY-088", kind="research", status="passed",
                cases_checked=sum(transitions.values()) + boxes + lists,
                description="V88 sharp join constructions, rectangles and binary product spans")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_boundary88(True, parser.parse_args().all_pairs))
