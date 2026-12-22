"""V88 decode three rank-four matrices from one padded loss and public size bounds."""

from collections import Counter
from fractions import Fraction as Q
from math import gcd, lcm, prod

if __package__:
    from .line87 import require
    from .marked88 import raw, diagonal
    from .valued88 import order
    from .fourtest88 import primes
else:
    from line87 import require
    from marked88 import raw, diagonal
    from valued88 import order
    from fourtest88 import primes

COPIES = (1, 5, 25)
LABEL, R, S = 125, 249, 8


def bounds(B, d, E):
    # B is only an upper bound on the unreplicated norm, E a common
    # multiple of the ramification indices. Use dyadic Q for the simulation.
    N = d*(B.bit_length()-1)
    L = B**(E*S)
    width = 8*(R+1)**N*L**2
    return N, L, 1 << width.bit_length()


def sample(rows, E, width):
    y = Q(1)
    for p, e, f, tag, orders in rows:
        require(E % e == 0, "integer scale")
        x = LABEL*Q(1, p**(S*(E//e)*tag))
        for copies, ks in zip(COPIES, orders, strict=True):
            x += copies*sum(Q(1, p**(S*(E//e)*k)) for k in ks)
        y *= ((width-R+x)/width)**(e*f)
    return y


def coefficients(z, N, L, width):
    # Positive root parameters mean there is no zero coefficient
    # before the end of the expansion. All denominators are <= L.
    ans = []
    for i in range(N+1):
        a = z.limit_denominator(L)
        if not a:
            break
        require((-1)**i*a > 0, "alternating nonzero coefficients")
        ans.append(a)
        z = (z-a)*width
    require(ans[0] == 1, "constant coefficient")
    return ans


def nonnegative_shift(poly, t):
    # For monic real-rooted P, every coefficient of P(t+X) is
    # nonnegative exactly when t is at least the largest root.
    a = [poly[0]]
    for c in poly[1:]:
        a = [a[0]] + [x+t*y for x, y in zip(a[1:], a)] + [t*a[-1]+c]
    return all(x >= 0 for x in a)


def roots(coeff):
    # Reciprocal polynomial is monic with rational roots. Scaling
    # by the common coefficient denominator makes all roots integral.
    D = lcm(*(x.denominator for x in coeff))
    poly = [int(x*D**j) for j, x in enumerate(coeff)]
    while len(poly) > 1:
        lo, hi = 0, R*D
        while hi-lo > 1:
            t = (lo+hi)//2
            if nonnegative_shift(poly, t):
                hi = t
            else:
                lo = t
        q = [poly[0]]
        for x in poly[1:]:
            q.append(x+hi*q[-1])
        require(q.pop() == 0 and hi > 0, "recover positive rational root exactly")
        poly = q
        yield Q(hi, D)


def split(value):
    # value = R minus a recovered root. Its denominator is a prime power.
    require(value.denominator > 1, "active root has a denominator")
    p = 2
    while value.denominator % p:
        p += 1
        require(p <= 10000, "diagnostic prime range")
    m = 0
    base = p**S
    while value.denominator > 1:
        require(value.denominator % p == 0, "prime power")
        value *= base
        m += 1
    n = int(value)
    slots = [[], [], []]
    tag = []
    while m >= 0:
        n, digit = divmod(n, base)
        for out in slots:
            digit, count = divmod(digit, 5)
            out.extend([m]*count)
        tag.extend([m]*digit)
        m -= 1
    require(not n and len(tag) == 1 and all(len(a) == 4 for a in slots),
            "rank multiplicities and unique marker")
    return p, tag[0], tuple(tuple(sorted(a)) for a in slots)


def decode(z, N, L, width):
    # These four inputs are all that the inverse receives.
    return Counter(split(R-u) for u in roots(coefficients(z, N, L, width)))


def check_table(rows, d, E, B, tally, sign):
    N, L, width = bounds(B, d, E)
    flat = Counter()
    for p, e, f, tag, orders in rows:
        if tag or any(any(a) for a in orders):
            flat[p, (E//e)*tag, tuple(tuple(E*k//e for k in a) for a in orders)] += e*f
    y = sample(rows, E, width)
    require(0 < y <= 1, "normalized product")
    # Perturb the actual rational product at half the stated tolerance.
    z = y + Q(sign, 8*L**2*width**(N+1))
    found = decode(z, N, L, width)
    require(found == flat, "all normalized Smith rows recovered")
    tally["decoded"] += 1
    tally["copies"] += sum(found.values())


def rational(a, b, tally):
    diags = [diagonal(raw(a, b, 1, i)) for i in (1, 2, 3)]
    product = prod(prod(x) for x in diags)
    rows = []
    for p in sorted(primes(product)):
        ks = [sorted(order(k, p) for k in xs) for xs in diags]
        rows.append((p, 1, 1, 0, ks))
    B = 2**product.bit_length()
    check_table(rows, 1, 1, B, tally, (-1)**a)


def quartic(conjugate, tagged):
    # t^2-t+3=0, K=Q(sqrt(-t)). Input variable is -t or -(1-t).
    zero = (0, 0, 0, 0)
    def main(e):
        return ((0, e, e, e), zero, zero)
    def other(e):
        return ((0, 0, 0, 2*e), (0, 0, 0, e), (0, 0, 0, e))
    def five(minus):
        return (zero, (0, 1, 1, 1), zero) if minus else (zero, zero, (0, 0, 0, 1))
    return [(3, 2, 1, int(tagged), (other if conjugate else main)(2)),
            (3, 1, 2, 0, (main if conjugate else other)(1)),
            (5, 1, 1, 0, five(not conjugate)),
            (5, 1, 1, 0, five(not conjugate)),
            (5, 1, 2, 0, five(conjugate))]


def check_quartic(conjugate, tally):
    # Rebuild the table directly in the two completions of L above
    # each rational prime by Hensel lifting the simple roots.
    rows = quartic(conjugate, False)
    counts = Counter()
    for (p, e, f, _, orders), a in zip(rows, (0, 1, 4, 4, 2), strict=True):
        t = a
        modulus = p
        for _ in range(3):
            t += modulus*(-((t*t-t+3)//modulus)*pow(2*t-1, -1, p) % p)
            modulus *= p
        require((t*t-t+3) % modulus == 0, "simple root")
        if conjugate:
            t = 1-t
        for j, (m, s) in enumerate(((-t, 2+t), (1+t, 1-t), (1, 1+2*t))):
            i, h = order(m, p), order(s, p)
            require(max(i, h) < 4 and [0, e*i, e*i, e*(i+h)] == list(orders[j]),
                    "independent local determinants")
            if i or h:
                counts[p, bool(i)] += f
            tally["lift"] += 1
    require(counts == {(3, True): 2 if conjugate else 1,
                       (3, False): 3 if conjugate else 6,
                       (5, True): 2, (5, False): 2}, "rank-weight counts")


def check_padding88(verbose=False, large=False):
    tally = Counter()
    for c in range(3, 45 if large else 13):
        for a in range(1, (c+1)//2):
            b = c-a
            if gcd(a, b) == 1:
                rational(a, b, tally)
    for c in (False, True):
        check_quartic(c, tally)
    for tag in (False, True):
        X, Y = (quartic(c, tag) for c in (False, True))
        require((sample(X, 2, 1024) == sample(Y, 2, 1024)) == (not tag),
                "ramification ambiguity and its removal")
        tally["conjugate"] += 1
        for sign, rows in ((1, X), (-1, Y)):
            check_table(rows, 4, 2, 2**51, tally, sign)
    check_table([], 1, 1, 1, tally, 1)
    if verbose:
        print(tally)
    return dict(id="NUM-PADDING-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 fixed-rate matrix loss, noisy coefficient recovery, "
                            "ramification ambiguity and exact recovery of local orders")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_padding88(True, parser.parse_args().all_pairs))
