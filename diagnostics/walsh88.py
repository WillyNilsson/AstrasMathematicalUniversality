"""V88, exact signed relabellings for the coefficient -1.
Use --maps r to print all local maps for 2*r bits per wire.
"""

from collections import Counter
from itertools import product
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


MODULUS = {1: 0b11, 2: 0b111, 3: 0b1011, 4: 0b10011, 5: 0b100101}


def sign(x, y):
    return 1-2*((x & y).bit_count() & 1)


def field(r):
    q = 1 << r

    def times(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a <<= 1
            if a >= q:
                a ^= MODULUS[r]
        return out

    mul = [[times(a, b) for b in range(q)] for a in range(q)]
    require(all(sorted(line) == list(range(q)) for line in mul[1:]), "finite field")
    return mul


def certificate(r):
    # Output words are (x,y) with x in the low r bits. An atom gives
    # input row P[i], row multiplier A[i] and column multiplier B[j].
    q, n = 1 << r, 1 << (2*r)
    mul = field(r)
    c = min(set(range(q)) - {mul[x][x] ^ x for x in range(q)})

    def form(x, y):
        return mul[x][x] ^ mul[x][y] ^ mul[c][mul[y][y]]

    def polar(x, y, a, b):
        return mul[x][b] ^ mul[y][a]

    pairs = [(z % q, z // q) for z in range(n)]
    values = [form(*z) for z in pairs]
    require(values[0] == 0 and all(values[1:]), "quadratic zero set")
    atoms = []
    # Independent choices of the two order-four skew matrices.
    for mask in range(q):
        p, a, b = [], [], []
        for x, y in pairs:
            p.append((x ^ (y & mask)) + q*(y ^ (x & ~mask)))
            a.append(sign(x | y, mask))
            b.append(sign(x | y, q-1-mask))
        atoms.append((p, a, b))
    # Nontrivial additive characters. Compute each row permutation by
    # evaluating the polar form against all coordinate unit vectors.
    for t in range(1, q):
        p = [sum((1 << j) for j in range(2*r)
                 if sign(t, polar(*z, *pairs[1 << j])) == -1) for z in pairs]
        a = [-sign(t, v) for v in values]
        b = [sign(t, v) for v in values]
        atoms.append((p, a, b))
    require(len(atoms) == 2*q-1, "label count")
    for p, a, b in atoms:
        require(sorted(p) == list(range(n)), "row permutation")
        require(all(abs(u) == 1 for u in a+b), "only signs")
    return atoms


def local_maps(r):
    # Maps read from output to input in Eto's convention. At an output
    # letter i take the source letter in 'source' with the given weight.
    n = 1 << (2*r)
    cols = list(reversed(range(n)))
    unit = [1]*n
    for p, a, b in certificate(r):
        rows = [n-1-i for i in p]
        yield [{"source": x, "weight": y}
               for x, y in ((rows, a), (rows, unit), (cols, b), (cols, unit))]


def raw_check(r, tally):
    n = 1 << (2*r)
    terms = list(local_maps(r))
    for letters in product(range(n), repeat=4):
        total = 0
        for atom in terms:
            x, y, z, t = [leg["source"][u] for leg, u in zip(atom, letters)]
            if x == y and z == t:
                w = 1
                for leg, u in zip(atom, letters):
                    w *= leg["weight"][u]
                # T_-1 contributes -1 exactly on a shared zero bit.
                for j in range(2*r):
                    if ((x | z) >> j) & 1 == 0:
                        w = -w
                total += w
        require(total == int(letters[0] == letters[1] and letters[2] == letters[3]),
                "raw four-leg restriction")
        tally["four-site entries"] += 1


def table_check(r, tally):
    q, n = 1 << r, 1 << (2*r)
    w = [[sign(i, j) for j in range(n)] for i in range(n)]
    atoms = certificate(r)
    for i in range(n):
        sums = [0]*n
        for k, (p, a, b) in enumerate(atoms):
            sums = [z+a[i]*u*v for z, u, v in zip(sums, w[p[i]], b)]
            if k+1 == q:
                require(sums == [q*int(i == j) for j in range(n)], "scaled identity")
        require(sums == [1]*n, "all coefficients equal to one")
        tally["table entries"] += n
    tally["permutations"] += len(atoms)


def mass_check(rng, r, tally):
    n = 1 << (2*r)
    # All four permutations are independent except for the matched
    # pairs in alternating samples. Permit signs, zeroes and rescaling.
    perms = [rng.sample(range(n), n) for _ in range(4)]
    if tally["budgets"] % 2:
        perms[1] = perms[0]
        perms[3] = perms[2]
    a, b, c, d = perms
    u, v, w, z = [[rng.randrange(-5, 6) for _ in range(n)] for _ in range(4)]
    left = [u[i]*v[i] if a[i] == b[i] else 0 for i in range(n)]
    right = [w[j]*z[j] if c[j] == d[j] else 0 for j in range(n)]
    mass = sum(left[i]*sign(a[i], c[j])*right[j] for i, j in product(range(n), repeat=2))
    require(mass**2 <= n*sum(x*x for x in left)*sum(y*y for y in right), "mass bound")
    tally["budgets"] += 1


def check_walsh88(verbose=False, large=False):
    tally, rng = Counter(), Random(880259)
    for r in range(1, 6 if large else 4):
        table_check(r, tally)
    for r in range(1, 3 if large else 2):
        raw_check(r, tally)
    for _ in range(300 if large else 48):
        mass_check(rng, rng.randrange(1, 4), tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-WALSH-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 explicit signed Walsh relabellings, four-site "
                            "maps for T_-1 and the coefficient budget")


if __name__ == "__main__":
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    parser.add_argument("--maps", type=int, choices=range(1, 6))
    args = parser.parse_args()
    if args.maps:
        print(json.dumps(list(local_maps(args.maps))))
    else:
        print(check_walsh88(True, args.all_pairs))
