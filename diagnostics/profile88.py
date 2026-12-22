"""V88 controls for two shared alphabets. Exact discrete tests plus quadrature."""

from collections import Counter
from fractions import Fraction
from itertools import product, combinations
from math import atan, cos, exp, fsum, hypot, log, log1p, pi, sin

if __package__:
    from .line87 import require
else:
    from line87 import require


def shears(q):
    # A and B have one matched seed each. The new seed tests x+x'.
    # Compare phase exponents modulo q on every old and new assignment.
    count = 0
    for x, u, b, c, y in product(range(q), repeat=5):
        z, d = (x+u) % q, (b-c) % q
        require((z-x) % q == u and (d+c) % q == b, "inverse on both labels")
        require((x*b+u*c+(x+u)*y-x*d-z*c-z*y) % q == 0, "matched seeds")
        require((x*b+x*c-x*((b+c) % q)) % q == 0, "shared origin")
        count += 1
    return count


def subsets(a):
    for k in range(len(a)+1):
        yield from combinations(a, k)


def discrete(counts, large):
    for q in range(2, 8 if large else 6):
        counts["matched"] += shears(q)
    for m in range(1, 6 if large else 5):
        for y in product(range(-1, 3), repeat=m):
            for x in range(-1, 3):
                # Signed sum of maxima. Keep repeated positions.
                r = sum((-1)**(1+len(j))*max((x, *j)) for j in subsets(y))
                require(r == max(0, min(y)-x), "shared variable inclusion-exclusion")
                r = sum((-1)**(1+len(j))*max(0, min(j)-x) for j in subsets(y) if j)
                require(r == max(0, max(y)-x), "independent variable inversion")
                counts["inversion"] += 1
    for y, z, t, k in product(range(-3, 4), range(-3, 4), range(-3, 4), range(1, 10)):
        b = y-k*(z-y)
        require(max(0, min(y, t)-b) == max(0, min(y, t, z)-b), "outward step")
        counts["outward"] += 1
    for n in range(2, 14):
        s = Fraction(n, 2) if n % 2 else Fraction(4*n+1, 4)
        vals = [1, 1]
        for j in range(120):
            vals.append((s-j)*vals[j]/(s+j+2))
            require(vals[-1] != 0, "cosine recurrence")
            counts["multipliers"] += 1
    require((Fraction(1)-1)/(1+1+2) == 0, "exceptional third frequency at exponent 1")
    counts["controls"] += 1


def midpoint(f, a, b, n):
    h = (b-a)/n
    return h*fsum(f(a+(i+0.5)*h) for i in range(n))


def profile(s, a, n):
    """Abel derivative applied to g(d) = d log(1+exp(-a/d))."""
    if s <= 0:
        return 0.0

    def inner(t):
        c = cos(t)
        r = s*c
        w = exp(-a/r)
        return c*(2*r*log1p(w) + a*w/(1+w))
    return (2/pi)*midpoint(inner, 0, pi/2, n)


def soft(r, a):
    return r*log1p(exp(-a/r)) if r else 0.0


def quadrature(counts, n):
    errors = []
    a = log(2)
    for d, loss in product((0.15, 0.5, 1, 2, 5), (a/2, a, 3*a/2)):
        back = midpoint(lambda t: profile(d*cos(t), loss, n), 0, pi/2, n)
        errors.append(abs(back-soft(d, loss)))
        require(errors[-1] < 2e-6, ("two-site quadrature", d, loss, errors[-1]))
        counts["two-site"] += 1
    # Compare angular separation with using only its total.
    # X={(0,0),(0,1)}, Y={(2,0),(2,1)}.
    angle = atan(2)
    width = hypot(2, 1)-1
    def extra(t):
        return profile(2*cos(t)-sin(t), a, n)
    joint = midpoint(extra, 0, angle, n)
    naive = soft(width, a)
    require(abs(midpoint(lambda t: 2*cos(t)-sin(t), 0, angle, n)-width) < 1e-5,
            "integrated separation")
    require(joint > naive+0.02, "averaging lost the angular dependence")
    # Order four at two, independent bits versus a cyclic group.
    require(soft(1, a/2)+soft(1, 3*a/2) > 2*soft(1, a), "nonlinear Smith data")
    require(profile(0, a, n) == 0 < soft(1, a), "intersection versus union")
    # Singular cosine exponent. Direct angular quadrature.
    require(abs(midpoint(lambda t: cos(3*t)*cos(t), -pi/2, pi/2, n)) < 1e-12,
            "third frequency at exponent one")
    counts["controls"] += 5
    return max(errors), joint, naive


def check_profile88(verbose=False, large=False):
    counts = Counter()
    discrete(counts, large)
    results = quadrature(counts, 512 if large else 192)
    if verbose:
        print(counts)
        print("max absolute error, two parallel segments, equal-width point pair", results)
    return dict(id="NUM-PROFILE-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 character probe shear, oriented separations, exterior intersection "
                            "and numerical controls for the angular transform")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_profile88(True, parser.parse_args().all_pairs))
