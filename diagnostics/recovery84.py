"""Probe efficient information in units of 1/(16 m^2), with error <= m."""
from random import Random


def learn84(m,read,rng,limit=None):
    if m<64 or m%4:
        raise ValueError('m >= 64, divisible by four')
    universe = set(range(2*m))
    calls = 0

    def query(c):
        nonlocal calls
        if limit is not None and calls>=limit:
            raise TimeoutError('probe budget')
        calls += 1
        return read(c)

    while True:
        c = frozenset(rng.sample(range(2*m),m))
        if query(c)>=8*m:
            break
    seed_cost = calls
    inside,outside = sorted(c),sorted(universe-c)
    i,j = inside[0],outside[0]
    h = [0]*(2*m)
    for y in outside:
        h[y] = 1 if query(c-{i}|{y})>m else -1
    for x in inside:
        h[x] = h[j]*(1 if query(c-{x}|{j})>m else -1)

    attempts = 0
    while True:
        attempts += 1
        pairs = []
        for sign in (-1,1):
            a = [x for x in inside if h[x]==sign]
            b = [x for x in outside if h[x]==sign]
            if len(a)!=len(b) or len(a)!=m//2:
                raise ValueError('unbalanced classes')
            rng.shuffle(b)
            pairs.extend(zip(a,b))
        rng.shuffle(pairs)
        split = m//2
        for fixed,free in [(pairs[:split],pairs[split:]),(pairs[split:],pairs[:split])]:
            keep = frozenset(x for x,y in fixed)
            length = 1<<(len(free)-1).bit_length()
            coeff = [0]*len(free)
            for row in range(length):
                bits = [(row&i).bit_count()%2 for i in range(len(free))]
                pos = keep | {p[b] for p,b in zip(free,bits)}
                neg = keep | {p[1-b] for p,b in zip(free,bits)}
                diff = query(pos)-query(neg)
                for i,b in enumerate(bits):
                    coeff[i] += diff if not b else -diff
            ref = keep | {p[int(v<0)] for p,v in zip(free,coeff)}
            base = query(ref)
            if 100*base>=16*m*m:
                break
        else:
            continue
        break

    def contrast(x,y):
        change = query(ref-{x}|{y})-base
        return 2 if change>2*m else -2 if change< -2*m else 0

    s = [0]*(2*m)
    for sign in (-1,1):
        a = sorted(x for x in ref if h[x]==sign)
        b = sorted(x for x in universe-ref if h[x]==sign)
        i,j = a[0],b[0]
        for y in b:
            s[y] = contrast(i,y)
        for x in a[1:]:
            s[x] = s[j]-contrast(x,j)
        total = sum(s[x] for x in a+b)
        for x in a+b:
            s[x] -= total//m
            if total%m or abs(s[x])!=1:
                raise ValueError('inconsistent estimates')
    return tuple(s),tuple(h),calls,seed_cost,attempts


def trial(m,seed):
    rng = Random(seed)
    signs = [(s,h) for s in (-1,1) for h in (-1,1)]*(m//2)
    rng.shuffle(signs)
    s,h = zip(*signs)
    def read(c):
        if len(c)!=m:
            raise AssertionError('split')
        z = 0 if sum(h[i] for i in c) else 16*sum(s[i] for i in c)**2
        if seed%3==0:
            return z+(-m if z else m)
        if seed%3==1:
            return z+(m if rng.getrandbits(1) else -m)
        return z+(m if z<8*m else -m)
    a,b,calls,first,attempts = learn84(m,read,Random(seed+8400),limit=300*m)
    for u,v in [(s,a),(h,b)]:
        if len({x*y for x,y in zip(u,v)})!=1:
            raise AssertionError('recovery')
    return calls,first,attempts


if __name__ == '__main__':
    for m in (64,80,128,256):
        runs = [trial(m,i) for i in range(30)]
        print('states',2*m,'mean',sum(t[0] for t in runs)/len(runs),
              'max',max(t[0] for t in runs),'max attempts',max(t[2] for t in runs))
