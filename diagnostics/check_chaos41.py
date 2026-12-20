"""Finite exact diagnostics plus floating-point trajectory checks for v41."""
from fractions import Fraction as Q
from itertools import combinations, product
from functools import lru_cache
from math import sin, pi, isclose


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def circle():
    checked = 0
    eps = Q(1, 256)
    for m in (2, 3, 4, 8):
        for T in range(1, 8):
            for h in range(7):
                radius = min(Q(1, 2), eps*m**h)
                start = radius/m**(T+h)
                x = start
                for _ in range(T+1):
                    require(min(x, 1-x) <= eps, (m, T, h))
                    x = (m*x) % 1
                require((start*m**(T+h)) % 1 == radius, 'endpoint')
                checked += 1
        z = Q(1, m+1)
        for t in range(16):
            require(min(z, 1-z) == Q(1, m+1), 'wrap threshold')
            z = (z*m) % 1
    # Exhaustive ambiguous pairs with a zero reference point on a rational mesh.
    for m in (2, 3, 4):
        for T in range(1, 6):
            n = 64*m**T
            surviving = [i for i in range(n) if all(min(i*m**j % n, -i*m**j % n) <= n//32
                                                     for j in range(T+1))]
            require(surviving == [0, 1, 2, n-2, n-1], (m, T, surviving))
            checked += 1
    return checked


def orbit(m, u, v, steps):
    out = [u, v]
    for _ in range(steps):
        out.append(m*out[-1]+out[-2]+sin(2*pi*out[-1])/(4*pi))
    return out


def coupled():
    # Real lifts. Use bounded horizons and explicit numerical tolerances.
    count = 0
    for m in (4, 6):
        a = m-.5
        b = m+.5+1/a
        for T in range(1, 7):
            for h in range(5):
                wanted = min(.5, a**h/256)
                lo, hi = 0., 1/256
                for _ in range(90):
                    mid = (lo+hi)/2
                    if orbit(m, 0., mid, T+h)[-1] < wanted:
                        lo = mid
                    else:
                        hi = mid
                seq = orbit(m, 0., lo, T+h)[1:]
                require(isclose(seq[-1], wanted, abs_tol=1e-11, rel_tol=0), seq)
                require(max(seq[:T+1]) <= 1/256+1e-12, seq)
                require(all(a-1e-10 <= v/u <= b+1e-10 for u, v in zip(seq, seq[1:])), seq)
                count += 1
            # Unknown preceding coordinate: fix x0 and shoot to x_T=0.
            delta = 1/256
            lo, hi = -1., 0.
            for _ in range(90):
                mid = (lo+hi)/2
                if orbit(m, mid, delta, T)[-1] < 0:
                    lo = mid
                else:
                    hi = mid
            witness = orbit(m, lo, delta, T)
            require(abs(witness[-1]) < 1e-10 and max(map(abs, witness[1:])) <= delta+1e-10,
                    witness)
            count += 1
    return count


@lru_cache(None)
def width(S):
    return max((u-S[0])*(S[-1]-u) for u in S)


def criteria(t):
    det = sum(((v-u)*(w-v)*(w-u))**2 for u, v, w in combinations(t, 3))
    variance = Q(4*sum((u-v)**2 for u, v in combinations(t, 2)), det)
    return min(width(S) for S in combinations(t, 4)), det, variance


def acceleration():
    scores = {t: criteria(t) for t in combinations(range(16), 6)}
    for j, name in enumerate(('Robust', 'D-optimal', 'Acceleration variance')):
        goal = (min if j == 2 else max)(v[j] for v in scores.values())
        winners = [t for t, v in scores.items() if v[j] == goal]
        print(name, [(t, Q(1, 2*scores[t][0]), scores[t][2]) for t in winners])
        if j == 0:
            require(goal == 25 and winners == [(0, 1, 5, 10, 13, 15), (0, 2, 5, 10, 14, 15)], winners)
        elif j == 1:
            require(winners == [(0, 1, 7, 8, 14, 15)], winners)
        else:
            require(winners == [(0, 6, 7, 8, 9, 15)], winners)
    require(scores[0, 3, 6, 9, 12, 15][0] == 18 and scores[0, 1, 2, 13, 14, 15][0] == 12,
            'controls')
    for S in combinations(range(16), 4):
        w = width(S)
        seq = [Q(1, 8)-Q((u-S[0])*(S[-1]-u), 4*w) for u in S]
        require(max(seq) == Q(1, 8) and min(seq) == -Q(1, 8), (S, seq))
    return len(scores)


def digits():
    count = 0
    for m in (2, 3, 4):
        for length, T, h in product(range(1, 4), range(3), range(4)):
            data = {}
            n = length+T+h
            for z in range(m**n):
                record = tuple((z//m**(n-length-i)) % m**length for i in range(T+1))
                future = z % m**length
                cell = data.setdefault(record, {})
                cell[future] = cell.get(future, 0)+1
            require(len(data) == m**(T+length), (m, length, T))
            require(all(len(c) == m**min(h, length) and set(c.values()) == {m**max(0, h-length)}
                        for c in data.values()), (m, length, T, h))
            count += 1
    return count


def check_chaos41():
    counts = [circle(), coupled(), digits(), acceleration()]
    print('Circle cases, coupled trajectories, digit models, acceleration schedules:', counts)
    return dict(id='NUM-CHAOS-041', kind='research', status='passed',
                description='Circle ambiguity, nonlinear lifts and optimal acceleration timing',
                cases_checked=sum(counts))


if __name__ == '__main__':
    print(check_chaos41())
