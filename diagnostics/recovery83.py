"""Recover two balanced orthogonal sign columns from noisy split information."""
from math import isqrt
from random import Random


def learn(m, oracle, rng, limit=None):
    """oracle(C) gives m^2 times efficient information with absolute error <2.
    Only m and a callable on balanced subsets of range(2*m) are supplied.
    """
    if m<4 or m%4:
        raise ValueError('m must be a positive multiple of four')
    states = set(range(2*m))
    calls = 0

    def amplitude(c):
        nonlocal calls
        if limit is not None and calls>=limit:
            raise TimeoutError('probe budget exhausted')
        calls += 1
        z = 4*round(oracle(c)/4)
        if z<0 or z>m*m or isqrt(z)**2!=z:
            raise ValueError('inconsistent observation')
        return isqrt(z)

    while True:
        c = frozenset(rng.sample(range(2*m),m))
        a = amplitude(c)
        if a:
            break
    if a==2:
        left,right = sorted(c),sorted(states-c)
        while True:
            d = c-{rng.choice(left)}|{rng.choice(right)}
            b = amplitude(d)
            if b==4:
                c,a = d,b
                break
    left,right = sorted(c),sorted(states-c)
    cache = {}

    def swap(i,j):
        if (i,j) not in cache:
            cache[i,j] = amplitude(c-{i}|{j})
        return cache[i,j]

    h = [0]*(2*m)
    for j in right:
        h[j] = 1 if swap(left[0],j) else -1
    for i in left:
        h[i] = h[right[0]]*(1 if swap(i,right[0]) else -1)
    s = [0]*(2*m)
    for sign in (-1,1):
        inside = [i for i in left if h[i]==sign]
        outside = [i for i in right if h[i]==sign]
        if len(inside)!=m//2 or len(outside)!=m//2:
            raise ValueError('inconsistent nuisance classes')
        i,j = inside[0],outside[0]
        for y in outside:
            s[y] = swap(i,y)-a
        for x in inside:
            s[x] = s[j]-(swap(x,j)-a)
        group = inside+outside
        total = sum(s[x] for x in group)
        for x in group:
            s[x] -= total//m
            if abs(s[x])!=1 or total%m:
                raise ValueError('inconsistent target signs')
    return tuple(s),tuple(h),calls


def instance(m,rng):
    pairs = [(s,h) for s in (-1,1) for h in (-1,1)]*(m//2)
    rng.shuffle(pairs)
    return tuple(zip(*pairs))


def experiment(m,seed):
    s,h = instance(m,Random(seed))
    queried = set()

    def noisy(c):
        if len(c)!=m:
            raise AssertionError('unbalanced')
        queried.add(c if 0 in c else frozenset(range(2*m))-c)
        raw = sum(s[x] for x in c)**2 if sum(h[x] for x in c)==0 else 0
        # Push every nonzero value down and every zero up, in scaled units.
        return raw+(-1.875 if raw else 1.875)
    u,v,calls = learn(m,noisy,Random(10000+seed),limit=100*m+500)
    for a,b in [(s,u),(h,v)]:
        if not all(x*y==a[0]*b[0] for x,y in zip(a,b)):
            raise AssertionError('recovery')
    return calls,len(queried)


def contrast(r,observe,rng,samples):
    """Sample an order witness on a specified cube of 2r switches.
    observe takes indices of switches set to one and returns unscaled information.
    """
    from math import prod
    from fractions import Fraction as F
    nodes = [0,-1,1]+[i for i in range(-r,r+1) if i and i%2==0]
    den = [prod(x-y for y in nodes if y!=x) for x in nodes]
    weights = [F(den[0],d) for d in den]
    estimates = []
    for x in nodes:
        estimates.append(sum(observe(rng.sample(range(2*r),r+x))
                             for _ in range(samples))*F(1,samples))
    return len(nodes)-1,abs(sum(w*y for w,y in zip(weights,estimates)))/sum(map(abs,weights))


if __name__ == '__main__':
    from math import comb
    for m in (4,8,16,32,64,128):
        results = [experiment(m,i) for i in range(50)]
        print('states',2*m,'possible',comb(2*m,m)//2,'mean probes',
              sum(x for x,y in results)/len(results),'max',max(x for x,y in results),
              'max distinct',max(y for x,y in results))
