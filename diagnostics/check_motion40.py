"""Finite exact diagnostics for v40. Python standard library only."""
from fractions import Fraction as Q
from itertools import combinations, product


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def optimal_schedule(T, n, b, s):
    q = n-2*b-s-1
    require(q > 0 and n-1 <= T, (n, T, b, s))
    extra = (T-n+1)//((n-1)//q)
    return tuple(i+(i//q)*extra for i in range(n)), q+extra


def span(times, b, s):
    q = len(times)-2*b-s-1
    return min(y-x for x, y in zip(times, times[q:]))


def schedules():
    count = 0
    for T in range(1, 11):
        for n in range(2, T+2):
            for lost in range(n-1):
                b, s = divmod(lost, 2)
                plan, value = optimal_schedule(T, n, b, s)
                best = max(span(t, b, s) for t in combinations(range(T+1), n))
                require(best == value == span(plan, b, s) and max(plan) <= T, plan)
                count += 1
    return count


def determinant_mod(matrix, p):
    a = [list(row) for row in matrix]
    d = 1
    for j in range(len(a)):
        i = next((i for i in range(j, len(a)) if a[i][j] % p), None)
        if i is None:
            return 0
        if i != j:
            a[i], a[j] = a[j], a[i]
            d *= -1
        d *= a[j][j]
        for k in range(j+1, len(a)):
            factor = a[k][j]*pow(a[j][j], -1, p)
            a[k] = [(x-factor*y) % p for x, y in zip(a[k], a[j])]
    return d % p


def packets():
    checked = 0
    for p in (5, 7, 11):
        for h in range(1, min(p, 8)+1):
            for k in range(1, h+1):
                for points in combinations(range(h), k):
                    rows = [[pow(t, j, p) for j in range(k)] for t in points]
                    require(determinant_mod(rows, p), (points, k))
                    checked += 1
    # Counterexample over the binary field: four scalar probes on two
    # coordinates cannot have every two independent.
    for queries in product(tuple(product(range(2), repeat=2)), repeat=4):
        require(any(not determinant_mod(pair, 2) for pair in combinations(queries, 2)), queries)
        checked += 1
    return checked


def feasible_velocity(times, values, eps):
    # At most one wrong reading. Intersect all pairwise slope intervals.
    regions = []
    for omit in range(len(times)):
        pairs = list(combinations([i for i in range(len(times)) if i != omit], 2))
        lo = max((values[j]-values[i]-2*eps)/(times[j]-times[i]) for i, j in pairs)
        hi = min((values[j]-values[i]+2*eps)/(times[j]-times[i]) for i, j in pairs)
        if lo <= hi:
            regions.append((lo, hi))
    require(regions, 'no feasible velocity')
    return min(x for x, _ in regions), max(y for _, y in regions)


def motion():
    eps = Q(1, 8)
    checked = 0
    for times in [(0, 3, 6, 9, 12, 15), (0, 1, 2, 13, 14, 15)]:
        L = span(times, 1, 0)
        limit = 2*eps/L
        worst = 0
        for bad in range(6):
            for signs in product((-1, 1), repeat=6):
                x, v = Q(-2, 5), Q(3, 7)
                y = [x+t*v+sign*eps for t, sign in zip(times, signs)]
                y[bad] += 10*signs[bad]
                lo, hi = feasible_velocity(times, y, eps)
                error = abs((lo+hi)/2-v)
                require(lo <= v <= hi and error <= limit, (times, signs))
                worst = max(worst, error)
                checked += 1
        # Witness non-identifiability at the exact bound, with two different bad positions.
        center = Q(times[0]+times[3], 2)
        for power, delta in [(1, eps), (3, Q(1, 2))]:
            truth = [((t-center)*2*delta/L)**power for t in times]
            common = [Q(0)]*4+[truth[4], -truth[5]]
            for sign in (-1, 1):
                require(sum(abs(a-sign*y)>eps for a, y in zip(common, truth)) <= 1, 'witness')
            if power == 1:
                require(feasible_velocity(times, common, eps) == (-limit, limit), common)
            checked += 1
        print('Times, retained span, exact worst velocity error, large-fault sample maximum:',
              times, L, limit, worst)
    return checked


def odd_powers():
    # Opposite trajectories with exact rational hidden parameters.
    checked = 0
    for times in [(0, 3, 6, 9, 12, 15), (0, 1, 2, 13, 14, 15)]:
        for i in range(3):
            start, end = times[i], times[i+3]
            for a, c in product((1, 3, 5), repeat=2):
                u = Q(1, 3)
                delta = (end-start)*u**a/2
                eps = delta**c
                x = -(start+end)*u**a/2
                pos = x
                readings = []
                for t in range(16):
                    if t in times:
                        readings.append(pos**c)
                    pos += u**a
                require(readings[i] == -eps and readings[i+3] == eps, readings)
                require(all(abs(y) <= eps for y in readings[i:i+4]), readings)
                require(abs(x) == delta*Q(end+start, end-start), (a, c))
                checked += 1
    return checked


def check_motion40():
    counts = [packets(), schedules(), motion(), odd_powers()]
    print('Packet tests, schedule optima, motion trials and witnesses, power windows:', counts)
    return dict(id='NUM-MOTION-040', kind='research', status='passed',
                description='Detector interpolation, schedule search and exact velocity bounds',
                cases_checked=sum(counts))


if __name__ == '__main__':
    print(check_motion40())
