"""Finite exact diagnostics for v34. No external dependencies."""
from itertools import product, combinations, combinations_with_replacement


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def lines(p, d):
    for i in range(d):
        for rest in product(range(p), repeat=d-i-1):
            yield (0,)*i+(1,)+rest


def logp(p, n):
    k = 0
    while n > 1 and n % p == 0:
        k += 1
        n //= p
    require(n == 1, n)
    return k


def profile(lengths, last):
    return tuple(sum(max(0, a-t) for a in lengths) for t in range(last+1))


def recover(size, d, rows, errors):
    h = [size]
    for column in zip(*rows):
        upper = sorted(column, reverse=True)[errors]
        h.append(max(h[-1]-d, upper))
    return tuple(h)


def direct(p, lengths, form):
    # Enumerate P, K-perp and the images in H=K-perp/K.
    mod = [p**(a+1) for a in lengths]
    scale = max(mod)
    d = len(mod)
    points = list(product(*(range(n) for n in mod)))
    def coords(x):
        if form == 'diagonal':
            return x
        sign = -1 if form == 'alternating' else 1
        return tuple(v for i in range(0, d, 2) for v in (x[i+1], sign*x[i]))
    def mul(k, x):
        return tuple(k*a % n for a, n in zip(x, mod))
    def pair(x, y):
        return sum(a*b*(scale//n) for a, b, n in zip(x, coords(y), mod)) % scale
    h = profile(lengths, max(lengths))
    rows = []
    for u in lines(p, d):
        k = tuple(i*(n//p) for i, n in zip(u, mod))
        perp = [x for x in points if pair(x, k) == 0]
        require(len(perp) == len(points)//p and k in perp, k)
        require(len(perp)//p == p**(sum(lengths)+d-2), 'target size')
        height = min(a for a, i in zip(lengths, u) if i)
        row = []
        for t, ht in enumerate(h):
            image = {mul(p**(t+1), x) for x in perp}
            # K intersects this subgroup in K or zero.
            value = logp(p, len(image))-int(k in image)
            lift = tuple(x//(p**(t+1)) for x in k)
            loss = 0 if t >= height else 2-int(pair(lift, k) != 0)
            require(ht-value == loss, (p, lengths, form, u, t, value, loss))
            row.append(value)
        rows.append(row[1:])
    require(recover(sum(lengths), d, rows, 0) == h, (lengths, rows))
    return len(rows)


def altered(rows, s, b):
    # All placements of s erased and b corrupted rows, with extremal replacements.
    ids = set(range(len(rows)))
    for erased in combinations(range(len(rows)), s):
        kept = sorted(ids-set(erased))
        for bad in combinations(kept, b):
            for extreme in (-100, 100):
                yield [rows[i] if i not in bad else (extreme,)*len(rows[i]) for i in kept]


def noise(p):
    # All lines in rank two with the standard diagonal symmetric form.
    cases = 0
    for lengths in combinations_with_replacement(range(1, 7), 2):
        ht = profile(lengths, 6)
        rows = []
        for u in lines(p, 2):
            a = min(e for e, v in zip(lengths, u) if v)
            nonzero = int(sum(v*v for v, e in zip(u, lengths) if e == a) % p != 0)
            rows.append(tuple(ht[t]-2*int(t < a)+nonzero*int(t == a-1) for t in range(1, 7)))
        for b in range((p-1)//2+1):
            for s in range(p-2*b):
                for observed in altered(rows, s, b):
                    require(recover(ht[0], 2, observed, b) == ht, (p, lengths, b, s))
                    cases += 1
    return cases


def sharp(p):
    # For rank two, exactly one common row and p disjoint rows.
    a = profile((1, 4), 4)
    b = profile((2, 3), 4)
    def tail(h, length):
        return tuple(v-2*int(t < length)+int(t == length-1) for t, v in enumerate(h))
    require(tail(a, 4) == tail(b, 3) and tail(a, 1) != tail(b, 2), p)
    require(a[0] == b[0] and a != b, p)
    require(tail(a, 4) == (3, 1, 0, 0, 0), a)
    require(tail(a, 1) == (4, 3, 2, 1, 0) and tail(b, 2) == (3, 2, 1, 0, 0), b)
    for errors in range(p//2+1):
        kept = 2*errors
        left = [tail(a, 4)]+[tail(a, 1)]*kept
        right = [tail(b, 3)]+[tail(b, 2)]*kept
        shared = left[:errors+1]+right[errors+1:]
        for rows in (left, right):
            require(sum(u != v for u, v in zip(shared, rows)) == errors, shared)
    return 1


def check_recovery34():
    n = 0
    for p in (2, 3, 5):
        for lengths in [(1,), (2,), (1, 1), (1, 2), (2, 2), (1, 3), (2, 3), (1, 4)]:
            if p**(sum(lengths)+len(lengths)) <= 10000:
                n += direct(p, lengths, 'diagonal')
        for form in ('alternating', 'symmetric'):
            for lengths in [(1, 1), (2, 2), (1, 1, 2, 2)]:
                if p**(sum(lengths)+len(lengths)) <= 10000:
                    n += direct(p, lengths, form)
    m = sum(noise(p) for p in (2, 3, 5))
    k = sum(sharp(p) for p in (2, 3, 5))
    print('Quotient lines, noisy inputs, boundary collisions:', n, m, k)
    return dict(id='NUM-RECOVERY-034', kind='research', status='passed',
                description='Direct paired quotients, damaged profiles and sharp collisions',
                cases_checked=n+m+k)


if __name__ == '__main__':
    print(check_recovery34())
