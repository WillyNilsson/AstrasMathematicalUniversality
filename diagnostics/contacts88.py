"""V88 exact rational tests of simultaneous contact, including the line cap."""

from collections import Counter
from math import gcd, prod

if __package__:
    from .line87 import require
else:
    from line87 import require


# Each case specifies a real weight at zero and (prime, root, weight).
# Weights are in quarters. 's' denotes a chosen local square root of two.
SAMPLES = (
    (4, ((2, "inf", 4),)),
    (0, ((2, "0", 4), (3, "inf", 4))),
    (0, ((2, "0", 1), (3, "1", 3), (5, "inf", 4))),
    (2, ((3, "0", 2), (5, "1", 4))),
    (3, ((7, "s", 5),)),
    (0, ((7, "s", 8),)),
    (0, ((7, "s", 3), (17, "s", 5))),
    (1, ((2, "1", 2), (7, "s", 2), (17, "s", 3))),
    (0, ((2, "1", 4), (3, "1", 4))),  # Overloaded control, deliberately last.
)


def det(u, v):
    return u[0]*v[1]-u[1]*v[0]


def dot(u, v):
    return u[0]*v[0]+u[1]*v[1]


def add(u, v, t):
    return u[0]+t*v[0], u[1]+t*v[1]


def mul(t, u):
    return t*u[0], t*u[1]


def rounded(n, d):
    require(d != 0, "rounding denominator")
    return (2*n+d)//(2*d)


def modulus(p, H):
    # Largest p-power <= H.
    q = 1
    while q*p <= H:
        q *= p
    require(q <= H < q*p, "exact exponent")
    return q


def root(p, q, mark):
    if mark == "inf":
        return (0, 1), (1, 0)
    if mark == "s":
        a = next(i for i in range(p) if (i*i-2) % p == 0)
        t = p
        while t <= q:
            a += t*((-(a*a-2)//t)*pow(2*a, -1, p) % p)
            t *= p
        require((a*a-2) % (q*p) == 0, "lift to the extra digit")
    else:
        a = int(mark)
    return (1, -a), (0, 1)


def scaled(u, A):
    return u[0]*A, u[1]


def kernel(data, A):
    u, v = (1, 0), (0, 1)
    for p, q, ell, _, _ in data:
        if dot(ell, u) % p == 0:
            u, v = v, u
        v = add(v, u, (-dot(ell, v)*pow(dot(ell, u), -1, q)) % q)
        u = mul(q, u)
    while True:
        a, b = scaled(u, A), scaled(v, A)
        if dot(a, a) > dot(b, b):
            u, v = v, u
        elif 2*abs(dot(a, b)) <= dot(a, a):
            return u, v
        else:
            v = add(v, u, -rounded(dot(a, b), dot(a, a)))


def coset(data, u, v):
    # Coefficients in a reduced basis. Impose ell/q = r = 1 mod p.
    i, j, m = 0, 0, 1
    for p, q, ell, r, _ in data:
        a, b = dot(ell, u), dot(ell, v)
        require(a % q == b % q == 0, "kernel at prime")
        col = (a//q, dot(r, u)), (b//q, dot(r, v))
        inv = pow(det(*col), -1, p)
        i += m*((det((1, 1), col[1])*inv-i)*pow(m, -1, p) % p)
        j += m*((det(col[0], (1, 1))*inv-j)*pow(m, -1, p) % p)
        m *= p
    return i, j, m


def nearest(t, m, w, u, v, A):
    a, b = scaled(u, A), scaled(v, A)
    z = add(t, scaled(w, A), -1)
    i = rounded(det(z, b), m*det(a, b))
    j = rounded(det(a, z), m*det(a, b))
    return add(add(w, u, m*i), v, m*j)


def sample(k, arch, places, prev, tally, bad):
    A, H = 2**(k*arch//4), 2**k
    data = []
    for p, mark, weight in places:
        q = modulus(p, 2**(k*weight//4))
        require(q > 1, "nonzero assigned order")
        data.append((p, q, *root(p, q, mark), mark))
    index = prod(q for _, q, *_ in data)
    P = prod(p for p, *_ in data)
    u, v = kernel(data, A)
    a, b = scaled(u, A), scaled(v, A)
    length = dot(a, a)
    require(abs(det(u, v)) == index and H*H//P <= A*index <= H*H,
            "determinant and covolume")
    require(length <= dot(b, b) and 2*abs(dot(a, b)) <= length,
            "Gauss reduced")
    tally["lattice"] += 1
    if prev is not None:
        w, B = prev
        oldindex = 1
        for p, mark, weight in places:
            q = modulus(p, 2**((k-4)*weight//4))
            oldindex *= q
            ell, _ = root(p, q, mark)
            require(dot(ell, u) % q == 0, "nesting")
        if det(w, u):
            require(det(w, u) % oldindex == 0, "common prime powers in determinant")
            require(dot(scaled(w, B), scaled(w, B))*length >= (B*oldindex)**2,
                    "two consecutive minima")
            tally["switch"] += 1
    if bad:
        require(length == 2 and det(u, (1, 1)) == 0, "collapse at one")
        tally["overloaded"] += 1
        return (u, A), False
    # Finite-sample selection only. No uniform bound on the waiting time.
    if 64*length < H*H:
        tally["skipped"] += 1
        return (u, A), False
    i, j, m = coset(data, u, v)
    w = add(mul(i, u), v, j)
    T = H+m*(max(map(abs, a))+max(map(abs, b)))
    x = nearest((T, T), m, w, u, v, A)
    y = nearest((T, -T), m, w, u, v, A)
    z = scaled(x, A)
    require(m == P and H <= min(z) and max(z) <= 64*P*H, "archimedean cone")
    g = gcd(*x)
    require(det(x, y) != 0 and det(x, y) % (g*index) == 0, "content divides residual")
    require(g <= abs(det(x, y))//index <= 2*(64*P)**2*P, "bounded content")
    tally["cone_and_content"] += 1
    X, Y = x[0]//g, x[1]//g
    for p, q, ell, r, mark in data:
        require(dot(ell, x) % (p*q) == q and dot(r, x) % p == 1, "exact coset")
        value = {"0": X, "inf": Y, "1": X-Y, "s": X*X-2*Y*Y}[mark]
        require(value % q == 0 and value % (p*q) != 0 and g % p, "primitive contact")
        tally["exact_order"] += 1
    return (u, A), True


def check_contacts88(verbose=False, large=False):
    tally = Counter()
    for case, (arch, places) in enumerate(SAMPLES):
        prev, count = None, 0
        bad = case == len(SAMPLES)-1
        require(arch+sum(t for _, _, t in places) == 8, "weight two")
        for k in range(20, (1025 if large else 133), 4):
            prev, used = sample(k, arch, places, prev, tally, bad)
            count += int(used)
        require(bad or count >= 2, "repeated success at tested scales")
    if verbose:
        print(tally)
    return dict(id="NUM-CONTACTS-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 exact contact lattices on the rational line, prescribed "
                            "local orders, content and a collapsing control")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_contacts88(True, parser.parse_args().all_pairs))
