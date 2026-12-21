"""V88 deterministic shift subgroups and their common surviving differences."""

from collections import Counter
from itertools import product

if __package__:
    from .line87 import require
    from .linear88 import translate
else:
    from line87 import require
    from linear88 import translate


def extend(H, n):
    # For a uniform next digit, the multiplier of a prefix weight has
    # mean 4/3. Minimize its weighted sum by testing just three options.
    masses = [1]*len(H)
    g = []
    for j in range(n):
        best = min((sum(w for w, v in zip(masses, H) if (a+v[j]) % 3 == 0), a)
                   for a in range(3))
        g.append(best[1])
        new = [w*(2 if (best[1]+v[j]) % 3 == 0 else 1) for w, v in zip(masses, H)]
        require(3*sum(new) <= 4*sum(masses), (n, j, "conditional average"))
        masses = new
    require(tuple(g) not in H, (n, "dependent generator"))
    return H+[translate(h, g, sign) for h in H for sign in (-1, 1)]


def group(n):
    H = [(0,)*n]
    while 2*(3*len(H))*2**n <= 3**n:
        H = extend(H, n)
        require(len(set(H)) == len(H), "group size")
        potential = sum(2**h.count(0) for h in H[1:])
        require(potential * 3**n <= (len(H)-1)*4**n, ("potential", n))
        require(2*potential < 2**n, ("union bound", n))
    require(6*len(H)*2**n > 3**n, ("constant loss", n))
    return H


def unique(n, H):
    D = list(product((1, 2), repeat=n))
    counts = Counter(translate(x, h) for x in D for h in H)
    keep = {x for x in D if counts[x] == 1}
    require(2*len(keep) > len(D), ("few survivors", n))
    for h in H:
        require({x for x in D if counts[translate(x, h)] == 1} == keep,
                ("different surviving sets", n, h))
    return len(H)*len(D), len(keep)


def check_group88(verbose=False, extended=False):
    count = 0
    for n in range(1, (24 if extended else 16)+1):
        H = group(n)
        count += 1
        if n <= (12 if extended else 8):
            c, kept = unique(n, H)
            count += c
            if verbose:
                print(f"n={n}  subgroup={len(H)}  common set={kept}/{2**n}")
        elif verbose:
            print(f"n={n}  subgroup={len(H)}  potential only")
    return dict(
        id="NUM-GROUP-088",
        kind="research",
        status="passed",
        cases_checked=count,
        description="V88 deterministic common shift subgroups and exact unique-cell recovery",
    )


if __name__ == "__main__":
    import argparse

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true", help="Extend through length 24")
    print(check_group88(True, parser.parse_args().all_pairs))
