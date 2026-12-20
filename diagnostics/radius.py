"""Finite exact checks for v25. Python standard library only."""
from itertools import product


def design(B, d):
    q = (B+d-1)//d
    h = (q-1).bit_length()
    if not h:
        return [(B, B)], 1, 0
    N = 1 << h
    b = min(h, (d+1).bit_length()-1)
    ell = (h-1)//b
    W = ((B+(1 << b)-1) >> b) << b
    if not B <= W <= min(B+d, N*d):
        raise AssertionError((B, d, W))
    queries = []
    seeds = set()

    def seed(i):
        if i not in seeds:
            queries.append((i, B))
            seeds.add(i)

    cur = W//N
    leaves = int(cur > 0)
    if cur:
        seed(cur)
    for i in reversed(range(h)):
        if cur:
            queries.append((cur, cur))
            cur *= 2
            leaves *= 2
        if i and i % b == 0:
            width = min(b, h-i)
            digit = (W >> i) % (1 << width)
            if digit:
                seed(digit)
                if cur:
                    queries.append((cur, digit))
                cur += digit
                leaves += 1
    if cur != W or len(queries) > h+1+2*ell or leaves >= 2*N:
        raise AssertionError((B, d, cur, W, queries))
    return queries, leaves, ell


def check_design(B, d):
    queries, leaves, ell = design(B, d)
    # Check every query and reconstruct the target row by reverse elimination.
    need = {B: 1}
    coeff = {}
    for a, b in reversed(queries):
        if not (1 <= a <= B and 1 <= b <= B and a+b <= B+d):
            raise AssertionError((B, d, a, b))
        if b == B:
            w = need.pop(a, 0)
        else:
            t = min(a+b, B)
            w = -need.pop(t, 0)
            for i in (a, b):
                need[i] = need.get(i, 0)-w
        key = tuple(sorted((a, b)))
        coeff[key] = coeff.get(key, 0)+w
    if any(need.values()) or sum(map(abs, coeff.values())) > 2*leaves-1:
        raise AssertionError((B, d, queries, need, coeff))
    total = {}
    for (a, b), w in coeff.items():
        for j, v in [(a, w), (b, w), (min(a+b, B), -w)]:
            total[j] = total.get(j, 0)+v
    if {j: v for j, v in total.items() if v} != {B: 1}:
        raise AssertionError((B, d, total))
    q = (B+d-1)//d
    h = (q-1).bit_length()
    if len(queries) > h+1+2*ell or 2*leaves-1 >= 4*(2*q-1):
        raise AssertionError((B, d, queries, leaves))


def check_radius():
    small = 0
    for B in range(1, 401):
        for d in range(1, B+1):
            check_design(B, d)
            small += 1
    large = 0
    for h in range(2, 101):
        for d in (1, 2, 3, 7, (1 << (h//2))-1, (1 << h)-1, 1 << h):
            for B in (d*(1 << (h-1))+1, d*(1 << h)-1, d*(1 << h)):
                check_design(B, d)
                large += 1
    nonlinear = 0
    for p in (1, 3, 5, 7):
        for x, y in product(range(-25, 26), repeat=2):
            if 2**(p-1)*abs(x**p-y**p) < abs(x-y)**p:
                raise AssertionError((p, x, y))
            nonlinear += 1
    # Coupled Euclidean cubic response, squared inequality with integer scaling.
    for a, b, c, d in product(range(-4, 5), repeat=4):
        r, s = a*a+b*b, c*c+d*d
        if 16*((r*a-s*c)**2+(r*b-s*d)**2) < ((a-c)**2+(b-d)**2)**3:
            raise AssertionError((a, b, c, d))
        nonlinear += 1
    # Cubic channels x, y, x+y, all with error one. Target 2x+y.
    # A common reply can hide a target separation of at most 4.
    max_diff = 0
    points = [(x, y, (x**3, y**3, (x+y)**3))
              for x, y in product(range(-3, 4), repeat=2)]
    for x, y, a in points:
        for u, v, b in points:
            if max(abs(i-j) for i, j in zip(a, b)) <= 2:
                max_diff = max(max_diff, abs(2*(x-u)+y-v))
    if max_diff != 4:
        raise AssertionError(max_diff)
    print('small depths, boundary depths, power inequalities, cubic pairs:',
          small, large, nonlinear, len(points)**2)
    return {'id': 'NUM-RADIUS-025', 'kind': 'research', 'status': 'passed',
            'description': 'Exact block designs, power differences and cubic ambiguity pairs',
            'cases_checked': small+large+nonlinear+len(points)**2}


if __name__ == '__main__':
    print(check_radius())
