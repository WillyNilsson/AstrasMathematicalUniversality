"""Finite exact diagnostics for v33. Python standard library only."""
from itertools import product
from math import prod


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def composite_tests(p, e):
    n = p**e
    points = list(product(range(n), repeat=2))
    steps = [(1, 0, 0, 1)]
    for i in range(2):
        steps = {((a*u+b*w) % n, (a*v+b*z) % n, (c*u+d*w) % n, (c*v+d*z) % n)
                 for a, b, c, d in steps
                 for u, v, w, z in [(p, 0, 0, 1), (1, 0, 0, p), (1, 1, 0, p),
                                    (0, -p, 1, 0), (1, 0, 1, p)]}
    count = 0
    for a, b, c, d in steps:
        kernel = [(x, y) for x, y in points if (a*x+b*y) % n == (c*x+d*y) % n == 0]
        for t in range(e+1):
            q = p**t
            layer = [(x, y) for x, y in kernel if x % q == y % q == 0]
            rad = sum(all((x*v-y*u) % (n*q) == 0 for u, v in layer) for x, y in layer)
            target = {(p*p*q*x % n, p*p*q*y % n) for x, y in points}
            require(len(target)*len(layer)*rad == (n//q)**2, (p, e, steps, t))
            count += 1
    return count


def partitions(size, minimum=1):
    if size == 0:
        yield ()
    for first in range(minimum, size+1):
        for rest in partitions(size-first, first):
            yield (first,)+rest


def lines(p, r):
    return (p**r-1)//(p-1)


def decode(p, total, sums):
    d = 0
    while lines(p, d) < total:
        d += 1
    require(lines(p, d) == total and total > 0, 'line count')
    h = sums[0]//total+2
    ranks = []
    for value in sums:
        lost = total*h-value
        candidates = [i for i in range(d+1) if 2*lines(p, i) == lost]
        require(len(candidates) == 1, (p, h, value))
        r = candidates[0]
        ranks.append(r)
        h -= r
    require(h == 0 and ranks[-1] == 0, ranks)
    return tuple(i+1 for i in range(len(ranks)-1) for _ in range(ranks[i]-ranks[i+1]))


def reconstruction(p):
    cases = 0
    for size in range(1, 16):
        for planes in partitions(size):
            total = lines(p, 2*len(planes))
            sums = [0]*(max(planes)+2)
            observed = []
            for a in sorted(set(planes)):
                # Count vectors of minimum active exponent a, then quotient by scalars.
                weight = lines(p, 2*sum(e >= a for e in planes))-lines(p, 2*sum(e > a for e in planes))
                target = list(planes)
                target.remove(a)
                target = [a]+[e+1 for e in target]
                observed.append([2*sum(max(e-t-1, 0) for e in target) for t in range(len(sums))])
                for t in range(len(sums)):
                    sums[t] += weight*2*sum(max(e-t-1, 0) for e in target)
            require(decode(p, total, sums) == tuple(sorted(planes*2)), (p, planes))
            # Test every possible subset of observed heights containing the minimum.
            for mask in range(1, 1 << len(observed)):
                if not mask & 1:
                    continue
                best = max(v for i, v in enumerate(observed) if mask >> i & 1)
                recovered = [t for t in range(1, len(best)-1)
                             for _ in range((best[t-1]-2*best[t]+best[t+1])//2)]
                if len(recovered) < len(planes):
                    recovered.insert(0, 0)
                recovered[0] += 1
                require(tuple(recovered) == planes, (planes, recovered))
            cases += 1
    return cases


def covering(p, a, b):
    # Pushforward for the p-sheeted cover of a connected sum of lens spaces.
    n, m = p**a, p**b
    mod = [n]+[m]*p
    kernel = [(0,)+tail for tail in product(range(m), repeat=p)
              if sum(tail) % m == 0]
    scale = max(mod)
    for t in range(max(a, b)+1):
        q = p**t
        layer = [v for v in kernel if all(x % q == 0 for x in v)]
        def zero(x, y):
            return sum((u//q)*v*(scale//s) for u, v, s in zip(x, y, mod)) % scale == 0
        rad = sum(all(zero(x, y) for y in layer) for x in layer)
        source = prod(max(1, s//q) for s in mod)
        target = max(1, n//q)*max(1, m//(p*q))
        require(target*len(layer)*rad == source, (p, a, b, t))
    return max(a, b)+1


def check_profiles33():
    counts = [sum(composite_tests(p, e) for p in (2, 3) for e in (2, 3, 4)),
              sum(reconstruction(p) for p in (2, 3, 5)),
              sum(covering(p, a, b) for p in (2, 3) for a in (1, 2, 3) for b in (1, 2))]
    print('Composite layers, recovery cases, covering layers:', counts)
    return dict(id='NUM-PROFILES-033', kind='research', status='passed',
                description='Composite kernels, aggregate reconstruction and lens space covers',
                cases_checked=sum(counts))


if __name__ == '__main__':
    print(check_profiles33())
