"""Partial noisy data certificate and exact searches for separating reports."""
from fractions import Fraction as F
from random import Random
if __package__:
    from .check84 import reduce_row,bits
else:
    from check84 import reduce_row,bits


def certify(n,observations,eps):
    """Inputs map oriented halves to rational readings. Assumes unit full information."""
    basis = {}
    peak = max(observations,key=observations.get)
    if observations[peak]<=eps:
        return None
    y = bits(peak,n)
    radius2 = 1-observations[peak]+eps
    if radius2<0:
        raise ValueError('inconsistent full information')
    blocked = False
    for c,value in observations.items():
        z = bits(c,n)
        raw = F(sum(u*v for u,v in zip(z,y)),n)**2
        margin = raw-value-eps
        if margin>0 and margin**2>radius2:
            blocked = True
        if value>eps:
            row = reduce_row(z,basis)
            if any(row):
                basis[next(i for i,v in enumerate(row) if v)] = row
    if not blocked or len(basis)!=n-2:
        return None

    def predict(c):
        z = bits(c,n)
        if any(reduce_row(z,basis)):
            return F(0)
        return F(sum(u*v for u,v in zip(z,y)),n)**2
    return predict,radius2


def noisy_trial(seed):
    n = 16
    rng = Random(seed)
    signs = [(u,v) for u in (-1,1) for v in (-1,1)]*4
    rng.shuffle(signs)
    s,h = zip(*signs)
    eps = F(1,1000)
    def true(c):
        if sum(h[i] for i in c):
            return F(0)
        return F(sum(s[i]*(20+h[i]) for i in c)**2,401*64)
    obs = {}
    def get(c):
        if 0 not in c:
            c = frozenset(range(n))-c
        if c not in obs:
            obs[c] = true(c)+rng.choice((-eps,eps))
        return obs[c]
    for _ in range(160):
        get(frozenset(rng.sample(range(n),n//2)))
    c = max(obs,key=obs.get)
    while True:
        candidates = [c-{i}|{j} for i in sorted(c) for j in sorted(set(range(n))-c)]
        d = max(candidates,key=get)
        if get(d)<=get(c):
            break
        c = d
    return obs,eps,true


def partitions(n,k):
    """Unlabelled nonempty cells via restricted growth words."""
    def extend(cells,i):
        if i==n:
            if len(cells)==k:
                yield cells
            return
        for j in range(len(cells)):
            yield from extend(cells[:j]+(cells[j]+(i,),)+cells[j+1:],i+1)
        if len(cells)<k:
            yield from extend(cells+((i,),),i+1)
    yield from extend((),0)


def pair_values(cells):
    r = (1,1,1,1,-1,-1,-1,-1)
    h = (1,1,1,-3,-1,-1,-1,3)
    def dot(u,v):
        return sum(F(sum(u[i] for i in c)*sum(v[i] for i in c),8*len(c)) for c in cells)
    hh = dot(h,h)
    narrow = dot(r,r)-(dot(r,h)**2/hh if hh else 0)
    broad = F(int(all(len({r[i] for i in c})==1 for c in cells)))
    return narrow,broad


def recover_raw(n,observe):
    """Recover the unordered split when the rounded scaled responses are raw squares."""
    states = set(range(n))
    c = frozenset(range(n//2))
    def star(ref):
        a,b = sorted(ref),sorted(states-ref)
        return [(a[0],j) for j in b]+[(i,b[0]) for i in a[1:]]
    if not round(observe(c)):
        c = next(c-{i}|{j} for i,j in star(c) if round(observe(c-{i}|{j})))
    base = round(observe(c))
    values = {}
    for i,j in star(c):
        delta = round(observe(c-{i}|{j}))-base
        diff = 2 if delta>0 else -2 if delta<0 else 0
        if not values:
            values[i] = 0
        if i in values:
            values[j] = values[i]+diff
        else:
            values[i] = values[j]-diff
    return frozenset(i for i,v in values.items() if v==max(values.values()))


if __name__ == '__main__':
    for k in (2,3):
        data = [(abs(a-b),p) for p in partitions(8,k) for a,b in [pair_values(p)]]
        print(k,len(data),max(data))
    for seed in range(10):
        obs,eps,_ = noisy_trial(seed)
        out = certify(16,obs,eps)
        print(seed,len(obs),out[1] if out else None)
