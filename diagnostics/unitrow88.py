"""V88, exact checks for bounded and unrestricted unit readings."""
from collections import Counter, deque
from itertools import product
from math import gcd

if __package__:
    from .line87 import require
else:
    from line87 import require


def dot(a, b):
    return sum(i*j for i, j in zip(a, b, strict=True))


def sq(a):
    return dot(a, a)


def rows_at_radius(d, radius):
    return [h for h in product(range(-radius, radius+1), repeat=d)
            if sq(h) <= radius**2]


def build(u, D, radius, short, tally):
    readings = {dot(h, D): h for h in short if not dot(h, u)}
    if gcd(*readings) != 1:
        tally["proper ideal"] += 1
        return
    m = max(readings)
    step = {0: (0, (0,)*len(u))}
    queue = deque([0])
    target = 1 % m
    while target not in step:
        a = queue.popleft()
        n, h = step[a]
        for x, v in readings.items():
            b = (a+x) % m
            if b not in step:
                step[b] = (n+1, tuple(i+j for i, j in zip(h, v, strict=True)))
                queue.append(b)
    n, h = step[target]
    k, rem = divmod(1-dot(h, D), m)
    require(not rem and n < m and k*k <= radius**2*sq(D), "remainder bound")
    w = tuple(i+k*j for i, j in zip(h, readings[m], strict=True))
    require(dot(w, u) == 0 and dot(w, D) == 1, (u, D, w))
    require(sq(w) <= 4*radius**4*sq(D), "unit norm")
    tally["joined"] += 1
    if 1 not in readings:
        tally["growth needed"] += 1


def local(u, p, D, tally):
    # Remove the common p part first. Kernel rows from one pivot detect
    # local proportionality of this representative to the target.
    a = list(u)
    while all(x % p == 0 for x in a):
        a = [x//p for x in a]
    j = next(i for i, x in enumerate(a) if x % p)
    e = tuple(range(len(a)))
    cross = []
    for i in e:
        h = tuple(a[j]*(i == k)-a[i]*(j == k) for k in e)
        require(not dot(h, u), "local annihilator")
        cross.append(dot(h, D) % p)
    lift = any(all((x*b-y) % p == 0 for x, y in zip(a, D, strict=True))
               for b in range(1, p))
    require(lift == (not any(cross)), (a, p, D))
    tally["lift" if lift else "detected"] += 1


def separated(q, B, tally):
    # Only the diagonal and two marked off-diagonal entries are stored.
    # A and 2 can be read at radius 2B. A unit needs a large coefficient.
    A = q*B-1
    require(A % 2 == 1 and A >= 3, "parameters")
    u = (1,)*(q*q) + (A, A*B+2)
    D = (1,)*(q*q) + (0, 0)
    a, r = divmod(A, q*q)
    v = (a+1,)*r + (a,)*(q*q-r) + (-1, 0)
    w = (2,) + (0,)*(q*q-1) + (B, -1)
    for h, z in ((v, A), (w, 2)):
        require(dot(h, u) == 0 and dot(h, D) == z and sq(h) <= (2*B)**2, "short")
    sol = tuple(i-(A-1)//2*j for i, j in zip(v, w, strict=True))
    require(dot(sol, u) == 0 and dot(sol, D) == 1, "unit")
    # All integral solutions in the two marked coordinates differ by
    # multiples of (AB+2,-A) since gcd(A,AB+2)=1.
    C = A*B+2
    j = sol[-2] % C
    require(gcd(A, C) == 1 and 2*min(j, C-j) >= B*(A-1), "long")
    tally["separation"] += 1


def check_unitrow88(verbose=False, large=False):
    tally = Counter()
    D = (1, 1, 0)
    for u in product(range(-4 if large else -2, 5 if large else 3), repeat=3):
        if any(u):
            for p in (2, 3, 5, 7):
                local(u, p, D, tally)
    for r in range(1, 7 if large else 4):
        short = rows_at_radius(3, r)
        for u in product(range(1, 9 if large else 5), repeat=3):
            build(u, D, r, short, tally)
    build((1, 2, 11), (1, 0, 0), 5, rows_at_radius(3, 5), tally)
    # At squared radius 26, the three-coordinate example needs growth.
    short = [h for h in rows_at_radius(3, 6) if sq(h) <= 26]
    build((1, 2, 11), (1, 0, 0), 6, short, tally)
    for q in range(2, 17 if large else 7):
        for B in range(2*q, (12 if large else 5)*q, 2):
            separated(q, B, tally)
    for p in range(2, 10001 if large else 101):
        require(3*abs(p-2*(p//2)) <= p, "phase")
        tally["phase"] += 1
    require(all(tally[name] for name in
                ("joined", "growth needed", "proper ideal", "lift", "detected")), tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-UNIT-ROW-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 local proportionality, finite residues, exact unit "
                            "readings and a family requiring quadratic growth")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_unitrow88(True, parser.parse_args().large))
