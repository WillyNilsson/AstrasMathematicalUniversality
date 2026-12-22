"""V88, exact checks of the gate average, joint errors and the two size obstructions."""
from collections import Counter
from fractions import Fraction
from itertools import product

if __package__:
    from .line87 import require
else:
    from line87 import require


def gates(tally):
    # Three letters scaled by 8 on a two-wire register. The ideal sum is 8I.
    idx = range(4)
    d = [[8*int(i == j) for j in idx] for i in idx]
    l = [[(i+2*j) % 5 - 2 for j in idx] for i in idx]
    g = [[16*int((i+j) % 3 == 2) for j in idx] for i in idx]
    t = [[d[i][j]-l[i][j]-g[i][j] for j in idx] for i in idx]
    letters = t, l, g
    energies = [sum(x*x for row in a for x in row) for a in letters]
    choices = []
    for k in idx:
        for x, y, z, w in product((-1, 1), repeat=4):
            signs = x*z, x*w, y*z, y*w

            def mask(a):
                return [[signs[i]*signs[j]*a[i ^ k][j ^ k] for j in idx] for i in idx]

            triple = list(map(mask, letters))
            for i, j in product(idx, repeat=2):
                require(sum(a[i][j] for a in triple) == d[i][j], "paired action")
                tally["fixed entries"] += 1
            choices.append(triple)
    return energies, choices


def apply(a, v, second):
    # Two routes on three bits, active on bits (0,1) and then (1,2).
    out = [0]*8
    for bit in (0, 1):
        ids = ([bit+2*i for i in range(4)] if second else [i+4*bit for i in range(4)])
        for k, row in zip(ids, a):
            out[k] = sum(x*v[j] for x, j in zip(row, ids))
    return out


def energy(v):
    return sum(x*x for x in v)


def circuits(v, e, choices, tally):
    readings = Counter()
    norms = []
    # b=1/2, a=1/2. Exactly the word LL has neither a G nor a T.
    for left in choices:
        before = [apply(a, v, False) for a in left]
        for right in choices:
            vals = {(i, j): apply(a, u, True)
                    for i, u in enumerate(before) for j, a in enumerate(right)}
            for pair, u in vals.items():
                readings[pair] += energy(u)
            norms.append(energy(vals[1, 1]))
            for k, val in enumerate(v):
                hi = sum(u[k] for ij, u in vals.items() if 2 in ij)
                kept = sum(u[k] for ij, u in vals.items() if 2 not in ij and 0 in ij)
                require(hi % (2*64) == 0 and vals[2, 2][k] % (4*64) == 0, "ideal")
                if any(u[k] % 64 for ij, u in vals.items() if 2 in ij):
                    tally["fractional summands"] += 1
                require(hi+kept+vals[1, 1][k] == 64*val, "sum")
                tally["joint entries"] += 1
    for i, j in product(range(3), repeat=2):
        require(16*readings[i, j] == len(choices)**2*energy(v)*e[i]*e[j], "second moment")
        tally["moments"] += 1
    require(16*min(norms) <= energy(v)*e[1]**2 < 16*max(norms), "common choice")
    tally["nonconstant errors"] += 1


def examples(q, w, tally):
    s = q*q
    # Flatten the two paired axes as a single row against a single column.
    total = Fraction()
    for i, j in product(range(s), repeat=2):
        val = Fraction(2)**(w*(i-j))
        lo = -val if i < j else 0
        hi = -val if i > j else 0
        require(hi % 2 == 0 and val+hi+lo == int(i == j), "diagonal")
        require(val == Fraction(2)**(w*i)*Fraction(2)**(-w*j), "product")
        total += lo*lo
        tally["rank one entries"] += 1
    require(total*(4**w-1) <= s, "geometric tail")
    require(0 < Fraction(s-1, s) < 1, "one retained diagonal entry")
    tally["radii"] += 2
    # For L=R/4+2^(-s)e supported on disjoint pieces (s>=4).
    eps2 = Fraction(1, 16)+Fraction(1, s*4**s)
    require(eps2 <= Fraction(1, 9) and Fraction(7, 4)**(s+1) > 2, "denominator loss")
    tally["large denominator"] += 1


def check_tolerance88(verbose=False, large=False):
    tally = Counter()
    e, choices = gates(tally)
    for k in range(4 if large else 1):
        circuits([((i+1)*(i+k+1)) % 11-5 for i in range(8)], e, choices, tally)
    for q in range(2, 9 if large else 5):
        for w in range(1, 7 if large else 3):
            examples(q, w, tally)
    require(tally["fractional summands"] > 0, tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-TOLERANCE-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 paired signs and shifts on overlapping wires, simultaneous "
                            "divisibility and real errors, size and slack obstructions")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_tolerance88(True, parser.parse_args().large))
