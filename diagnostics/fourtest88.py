"""V88 one binary array, every relevant prime and the two arithmetic covers."""

from collections import Counter
from math import gcd, prod

if __package__:
    from .line87 import require
    from .marked88 import raw
    from .paired88 import rank, det
else:
    from line87 import require
    from marked88 import raw
    from paired88 import rank, det


def primes(n):
    require(n >= 1, "positive argument")
    p, out = 2, set()
    while p*p <= n:
        if n % p == 0:
            out.add(p)
        while n % p == 0:
            n //= p
        p += 1
    if n > 1:
        out.add(n)
    return out


def check_pair(a, b, tally):
    c = a+b
    A, B = a*b*c, (a+2*b)*(2*a+b)*(b-a)
    D = a*a+a*b+b*b
    for j, (m, x, y, s) in enumerate(((a, b, -c, a+2*b), (b, a, -c, 2*a+b),
                                       (c, -a, -b, b-a)), 1):
        mat = raw(a, b, 1, j)
        if j == 3:
            mat = [[-x for x in row] for row in mat]
        require(mat == [[0, 0, 0, m], [0, x, y, 0], [0, y, x, 0], [m, 0, 0, 0]],
                "same signed array")
        require(det(mat) == m**3*s and x-y == s and x+y == -m, "signed determinant")
        tally["frame"] += 1
        for p in primes(m*s) | {2, 3, 5, 7}:
            expected = 1 if m % p == 0 else (3 if s % p == 0 else 4)
            require(rank(mat, p) == expected, "rank at actual prime")
            tally["rank"] += 1
        require(2 % gcd(m, s) == 0, "within-cut overlap")
    require(gcd(D, A) == 1 and 4*D**3 == 27*A**2 + B**2, "degree six")
    g = gcd(27*A**2, B**2)
    require(108 % g == 0, "bounded content at degree six")
    r, s = 27*A**2//g, B**2//g
    require(gcd(r, s) == 1 and c**6 <= 216*(r+s), "height after normalization")
    require((108*(A*B*D)**3) % (r*s*(r+s)) == 0, "no new contact outside factors")
    tally["six"] += 1
    if 2*(b-a) <= c:
        x, y = (b-a)**2, 4*a*b
        g = gcd(x, y)
        r, s = x//g, y//g
        require(x+y == c*c and 4 % g == 0, "second cover")
        require(0 < r < s and r+s <= 2*(s-r) and c*c <= 4*(r+s), "separated image")
        require(gcd(r, s) == 1 and (4*(A*(b-a))**2) % (r*s*(r+s)) == 0, "radical support")
        tally["wide"] += 1
    # Compare primary losses and the extra factors directly by prime sets.
    marks = [a, b, c]
    extra = [a+2*b, 2*a+b, b-a]
    missed = sum(len(primes(x) & primes(y)) for x, y in zip(marks, extra))
    require(missed == 1, "exactly one common factor 2")
    many = prod(prod(primes(y)-primes(x)) for x, y in zip(marks, extra))
    require(2*many == prod(primes(B))*(9 if (b-a) % 3 == 0 else 1), "overlap at 3")
    tally["cross"] += 1


def check_fourtest88(verbose=False, large=False):
    tally = Counter()
    for c in range(3, (193 if large else 49)):
        for a in range(1, (c+1)//2):
            b = c-a
            if gcd(a, b) == 1:
                check_pair(a, b, tally)
    for n in range(1, 1+(14 if large else 9)):
        c = 3**(2**n)
        b = c-1
        require(b % 2**(n+1) == 0 and c <= 2*(b-1), "endpoint sequence")
        tally["boundary"] += 1
    if verbose:
        print(tally)
    return dict(id="NUM-FOURTEST-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 four-by-four abc criterion on every prime of the "
                            "determinants, degree-six and separation identities")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_fourtest88(True, parser.parse_args().all_pairs))
