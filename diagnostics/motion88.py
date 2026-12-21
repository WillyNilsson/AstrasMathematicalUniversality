"""V88, arithmetic charges from plane curves and independent site motions.

The disk constants and all 159 intervals in sixloss.md use exact fractions.
The independent support and entropy tests use floating point with tolerances.
"""

from fractions import Fraction as F
from math import atan2, cos, hypot, isqrt, log, log1p, pi, sin, sqrt
from random import Random

if __package__:
    from .line87 import require
else:
    from line87 import require


def lo(x):
    require(x >= 0, "negative radicand")
    return F(isqrt(int(x*10**36)), 10**18)


def hi(x):
    return lo(x)+F(1, 10**18)


def logarithm(m):
    t = F(m-1, m+1)
    total = sum(2*t**j/j for j in range(1, 65, 2))
    return total, total+2*t**65/(65*(1-t*t))


def certificate(verbose):
    v, w = lo(2), hi(2)
    k, K = logarithm(2)
    l, L = (x/2 for x in logarithm(3))
    a, A = k/w, K/v
    u, U = k*(v-1)/2, K*(w-1)/2
    p = (l+u-hi(L*L-2*l*u-u*u))/2
    P = (L+U-lo(l*l-2*L*U-U*U))/2
    q, Q = p-U, P-u
    t, T = p/(L-q), P/(l-Q)
    c, C = t/(w*(1-t)), T/(v*(1-T))
    r, R = (k-A)/2+q, (K-a)/2+Q
    require(0 < q < Q < p < P < l and 0 < t < T < 1 and 0 < r < R, "parameters")
    require((K-r)/2 < F(282209, 10**6) and c/2 > F(17186, 10**5), "loss")
    require(L/w < F(389, 1000) and 2*L/v < a*2, "range or path order")
    require(R+C*(2*L-k)*(1-1/w) < a, "proposed radius")
    require(2*L*(1-1/w) < a and 2*L/v < 2*a, "hull coordinates")
    require(k-A+a*(v-1) > 0, "endpoint numerator")
    endpoint = (k-A+a*(v-1))/(1+hi(1+(w-1)**2))
    require((K-endpoint)/2 < F(249081, 10**6), "equality case")

    def lower_q(x):
        return l-hi(L*L-x*x)

    def upper_q(y):
        return L-lo(l*l-y*y)

    d, b = F(51, 1000), F(23, 100)
    require(b < a/2 and w*(b-lower_q(b)-u) < d, "small p range")
    require(a-2*(P+(C+1/v)*d) > F(41, 1000), "quadratic")
    require(T*(R+C*d)/2 < F(25, 1000), "curvature")
    require(a*t > F(16, 100) and
            (R+C*d)*(1+hi(1+T*T))-(k-A) < F(11, 100), "endpoints")
    margins = []
    for j in range(230, 389):
        x, y = F(j, 1000), F(j+1, 1000)
        low_t = lower_q(x)/max(y, A-x)
        high_t = upper_q(y)/max(x, a-y)
        require(0 < low_t <= high_t and y-lower_q(x) > U, "interval signs")
        allowed = (k-A+a*low_t)/(1+hi(1+high_t**2))
        claimed = R+C*w*(y-lower_q(x)-u)
        require(allowed > claimed, ("disk interval", j, float(allowed-claimed)))
        margins.append(allowed-claimed)
    if verbose:
        print("smallest interval margin", float(min(margins)),
              "at", margins.index(min(margins))+230, "thousandths")
        print("loss constant upper and slope lower", float((K-r)/2), float(c/2))
    return len(margins)+2


def polar(phi):
    return cos(phi), sin(phi)


def dot(a, b):
    return a[0]*b[0]+a[1]*b[1]


def minus(a, b):
    return a[0]-b[0], a[1]-b[1]


def exponent(extended):
    # Test the proposed disk against both arcs, the chord and their endpoints.
    # Include d = 0, 1 and the transition between the two radius formulas.
    n, m = (90, 43) if extended else (20, 17)
    cases = 0
    for i in range(1, n):
        b = pi*i/(2*n)
        c, s = cos(b), sin(b)
        for d in [j/n for j in range(n+1)]+[min(1.0, s*s/(c*(1+c)))]:
            a = (1+d)/2
            g = atan2(d*(1+c), s)
            center2 = ((a-d)*c, (a-d)*s)
            start, end = (a*c, -a*s), (center2[0]-d, center2[1])
            normal = polar(g)
            offset, rad = ((0, 0), a) if g <= b else (center2, d)
            far = tuple(z+rad*h for z, h in zip(offset, normal))
            r = dot(minus(far, start), normal)/2
            point = tuple(z-r*h for z, h in zip(far, normal))
            require(abs(dot(minus(end, start), normal)) < 1e-12, "chord normal")
            require(a-d+r >= (3-c)/4-1e-12, ("inradius", b, d))
            if not d:
                require(abs(a+r-(3-c)/4) < 1e-12, "balanced equality")
            for j in range(m+1):
                u1 = polar(b*(2*j/m-1))
                u2 = polar(b+(pi-b)*j/m)
                require(dot(point, u1)+r <= a+1e-12 and
                        dot(minus(point, center2), u2)+r <= d+1e-12,
                        ("disk support", b, d, j))
            cases += 1
    return cases


def hull(points):
    def chain(points):
        answer = []
        for p in points:
            while len(answer) >= 2:
                v = minus(answer[-1], answer[-2])
                w = minus(p, answer[-2])
                if v[0]*w[1] > w[0]*v[1]:
                    break
                answer.pop()
            answer.append(p)
        return answer[:-1]

    return chain(sorted(points))+chain(sorted(points, reverse=True))


def cap_integral(poly):
    """Integral of h_D on [3pi/4,5pi/4] by dividing at edge normals."""
    left, right = 3*pi/4, 5*pi/4
    cuts = [left, right]
    length = 0
    for v, w in zip(poly, poly[1:]+poly[:1]):
        x, y = minus(w, v)
        length += hypot(x, y)
        t = atan2(-x, y) % (2*pi)
        if left < t < right:
            cuts.append(t)
    integral = 0
    cuts.sort()
    for lo, hi in zip(cuts, cuts[1:]):
        integral += max(dot(x, (sin(hi)-sin(lo), cos(lo)-cos(hi))) for x in poly)
    return integral, length/2


def profiles(extended, verbose):
    # Generate feasible residuals directly by integrating different
    # fractions of the two arcs, with no price evaluation.
    rng = Random(88040)
    v = sqrt(2)
    k, l = log(2), log(3)/2
    a, u = k/v, k*(v-1)/2
    p0 = (l+u-sqrt(l*l-2*l*u-u*u))/2
    q0 = p0-u
    r = (k-a)/2+q0
    t = p0/(l-q0)
    slope = t/(v*(1-t))
    require(abs((p0*p0+(l-q0)**2)-l*l) < 1e-14, "tangent identity")

    def draw():
        if rng.randrange(2):
            phi = rng.uniform(0, pi/4)
            return l*sin(phi), l*(1-cos(phi))
        n = rng.randrange(1, 13)
        p, q = 0, 0
        for j in range(n):
            x, y = (j*pi/(4*n), (j+1)*pi/(4*n))
            weight = l*sqrt(rng.random())
            p += weight*(sin(y)-sin(x))
            q += weight*(cos(x)-cos(y))
        return p, q

    def residuals(p, q, b, d):
        return [(p, q), (b, -d), (a-p-b, d-q)]

    def test(poly, atoms, goal):
        integral, width = cap_integral(poly)
        answer = k*integral/2+sum(max(dot(x, u) for x in poly) for u in atoms)
        require(answer/width >= goal-1e-11, ("shape", poly, atoms, goal, answer/width))
        return answer/width

    segment = [(0, 0), (0, 1)]
    require(abs(test(segment, residuals(p0, q0, p0, q0), r)-r) < 1e-12,
            "saturated residual relaxation")
    cases, small, asym = 0, 0, 0
    while cases < (18000 if extended else 1200):
        p, q = draw()
        b, d = draw()
        delta = (p-q+b-d-2*u)/v
        if delta < 0:
            continue
        poly = hull([(rng.randrange(-25, 26), rng.randrange(-25, 26))
                     for _ in range(rng.randrange(2, 11))])
        if len(poly) < 2:
            continue
        test(poly, residuals(p, q, b, d), r+slope*delta)
        small += max(p, b) <= .23
        asym += len(poly) == 3
        cases += 1
    require(0 < small < cases and asym, "both branches and triangles")
    if verbose:
        print("small, large and triangles", small, cases-small, asym)
    return cases+1


def entropies():
    # A rectangle obtained by varying two independent coordinates.
    ordered = [((0, j), (i, 1)) for j in (1, 2) for i in (0, 2)]
    require(len(set(ordered)) == 4 and all(i != j for word in ordered for i, j in word),
            "rectangle")
    require(all(len({tuple(pair[k] for pair in word) for word in ordered}) == 2
                for k in (0, 1)), "reports")
    # Sharpness in one copy. The ratios approach the threshold from above.
    ratios = []
    for j in (3, 10, 30, 100):
        e = 10.0**(-j)
        h = -(1-2*e)*log1p(-2*e)-2*e*log(e)
        h1 = -(1-e)*log1p(-e)-e*log(e)
        ratios.append(h1/h)
    require(min(ratios) >= .5-1e-14 and abs(ratios[-1]-.5) < 1e-10, "entropy limit")
    require(log(2)+(1-1/sqrt(3))*log(1.5) < log(6)/2-0.03, "alternating hexagon")
    return 6


def check_motion88(verbose=False, extended=False):
    counts = dict(certificate=certificate(verbose), arcs=exponent(extended),
                  profiles=profiles(extended, verbose), entropies=entropies())
    if verbose:
        print(counts)
    return dict(id="NUM-MOTION-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 disk certificate, two-arc supports, asymmetric spreads and entropy tests")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_motion88(True, parser.parse_args().all_pairs))
