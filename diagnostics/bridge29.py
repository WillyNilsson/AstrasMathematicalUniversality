"""Finite exact diagnostics for v29. Standard library only."""
from math import isqrt, prod


def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n)+1))


def sign(a, p):
    s = pow(a, (p-1)//2, p)
    return -1 if s == p-1 else s


def check_parity():
    count = 0
    for r in range(2, 10):
        full = (1 << r)-1
        # The coboundary of a ridge joins the two incident facets.
        image = {0}
        for i in range(1, r):
            b = 1 | (1 << i)
            image |= {x ^ b for x in image}
        for v in range(full+1):
            if (v in image) != (v.bit_count() % 2 == 0):
                raise AssertionError((r, v))
            faces = {full ^ (v ^ a) for a in image}
            if not all(any((f & mask) == mask for f in faces)
                       for mask in (full ^ (1 << j) for j in range(r))):
                raise AssertionError((r, v, faces))
            if (full in faces) != (v in image):
                raise AssertionError((r, v))
            count += 1
    return count


def check_local(p, q, a, b, limit):
    D = p*q
    if not (p != q and prime(p) and prime(q) and p % 8 == q % 8 == 1
            and D == a*a-2*b*b and sign(p, q) == sign(q, p) == 1):
        raise AssertionError((p, q, a, b))
    old = [pow(2, (l-1)//4, l) for l in (p, q)]
    if prod(1 if z == 1 else -1 for z in old) != 1 or sign(a, p) != -1:
        raise AssertionError((p, q, old))
    y2 = 0 if D % 16 == 1 else 2
    if not any((x**4-D-2*y2*y2) % 32 == 0 for x in (1, 3)):
        raise AssertionError(('2', D))
    count = 1
    for l in (p, q):
        roots = [y for y in range(l) if (2*y*y-1) % l == 0]
        if len(roots) != 2:
            raise AssertionError(l)
        for y in roots:
            f, g = (a-2*b*y) % l, (a+2*b*y) % l
            if sorted((f, g)) != [0, (2*a) % l]:
                raise AssertionError((l, y))
            if l == p and sign(f or g, p) != -1:
                raise AssertionError((p, y))
            count += 1
    for l in range(3, limit+1, 2):
        if not prime(l) or l in (p, q):
            continue
        roots = {}
        for y in range(l):
            roots.setdefault((2*y*y) % l, []).append(y)
        pts = 0
        # Affine chart and the points over infinity, normalized modulo l.
        for X, Z in [(x, 1) for x in range(l)]+[(1, 0)]:
            U, V = X*X, Z*Z
            for Y in roots.get((U*U-D*V*V) % l, []):
                f = a*U-2*b*Y-D*V
                g = a*U+2*b*Y-D*V
                h = f+2*D*V
                if ((f*g-D*(U-a*V)**2) % l or
                        (f*h-2*(b*U-a*Y)**2) % l or
                        (f % l == 0 and h % l == 0)):
                    raise AssertionError((D, l, X, Z, Y))
                if Y == 0 and sign(D, l) != 1:
                    raise AssertionError(('old', D, l))
                pts += 1
        if not pts or (pts-l-1)**2 > 4*l:
            raise AssertionError((D, l, pts))
        count += pts
    print('D, old residues, tangent sign, finite checks:', D, old, sign(a, p), count)
    return count


def check_padic_branches():
    p, q, a, b = 73, 89, 83, 14
    # Lift the two local branches at 73, checking the Hilbert symbol
    # on the branch where f is a nonunit as well.
    count = 0
    for z in range(p):
        for root in (16, 57):
            y = root
            for mod in (p, p*p):
                err = 2*y*y-1+p*q*z**4
                y += mod*((-err//mod)*pow(4*y, -1, p) % p)
            if (2*y*y-1+p*q*z**4) % p**3:
                raise AssertionError((z, y))
            f = a-2*b*y-p*q*z*z
            g = a+2*b*y-p*q*z*z
            if sign(f if f % p else g, p) != -1:
                raise AssertionError((z, f, g))
            if f % (p**3):
                while f % p == 0:
                    f //= p
                if sign(f, p) != -1:
                    raise AssertionError((z, f))
            count += 1
    return count


def check_bridge29():
    parity = check_parity()
    branches = check_padic_branches()
    local = sum(check_local(*params) for params in [
        (73, 89, 83, 14, 499), (17, 433, 97, 32, 199),
        (73, 353, 163, 20, 199)])
    print('parity vectors, lifted branches:', parity, branches)
    return {'id': 'NUM-BRIDGE-029', 'kind': 'research', 'status': 'passed',
            'description': 'Parity quotients, finite local charts and lifts at 73',
            'cases_checked': parity+branches+local}


if __name__ == '__main__':
    print(check_bridge29())
