"""Reproduce the symmetry, noise, representation and random-walk checks."""
from fractions import Fraction as F
from itertools import combinations
from random import Random
if __package__:
    from .recovery84 import trial
else:
    from recovery84 import trial


def bits(c,n):
    return [1 if i in c else -1 for i in range(n)]


def reduce_row(row,basis):
    # Fraction-free elimination by cross multiplication.
    from math import gcd
    for p,b in basis.items():
        if row[p]:
            row = [b[p]*x-row[p]*y for x,y in zip(row,b)]
            g = gcd(*row)
            if g:
                row = [x//g for x in row]
    return row


def infer(n,read):
    """Random halves, then an improving-swap search for a full-value split."""
    rng = Random(84)
    basis = {}
    seen = {}
    def get(c):
        c = c if 0 in c else frozenset(range(n))-c
        if c not in seen:
            seen[c] = read(c)
        return seen[c]
    for _ in range(128):
        c = frozenset(rng.sample(range(n),n//2))
        if get(c)>0:
            row = reduce_row(bits(c,n),basis)
            if any(row):
                basis[next(i for i,v in enumerate(row) if v)] = row
    if not basis:
        raise ValueError('no informative report')
    c = max(seen,key=seen.get)
    while get(c)!=1:
        nxt = next((c-{i}|{j} for i in sorted(c) for j in sorted(set(range(n))-c)
                    if get(c-{i}|{j})>get(c)),None)
        if nxt is None:
            raise ValueError('no full-value witness')
        c = nxt
    peak = bits(c,n)
    # A missing raw target response certifies a nontrivial nuisance space.
    if not any(z==0 and sum(a*b for a,b in zip(bits(d,n),peak))!=0
               for d,z in seen.items()):
        raise ValueError('no certificate of a nuisance direction')
    def predict(d):
        y = bits(d,n)
        if any(reduce_row(y,basis)):
            return F(0)
        return F(sum(a*b for a,b in zip(y,peak)),n)**2
    return predict,len(basis),len(seen)


def check84(verbose=False):
    m = 8
    n = 2*m
    signs = [(s,h) for s in (-1,1) for h in (-1,1)]*(m//2)
    Random(984).shuffle(signs)
    s,h = zip(*signs)
    def value(c,s=s,h=h,m=m):
        return F(sum(s[i] for i in c),m)**2 if sum(h[i] for i in c)==0 else F(0)
    predict,rank,probes = infer(n,value)
    if rank!=n-2:
        raise AssertionError('span')
    allsets = {frozenset((0,)+tail) for tail in combinations(range(1,n),m-1)}
    for c in allsets:
        if predict(c)!=value(c):
            raise AssertionError('prediction')
    if verbose:
        print('span rank',rank,'distinct probes',probes,'held out',len(allsets)-probes)
    count = len(allsets)
    rates = set()
    for i,j in combinations(range(n),2):
        changed = sum(value(c)!=value(c^{i,j}) for c in allsets if (i in c)!=(j in c))
        rate = F(changed,len(allsets))
        if (rate==0)!=(signs[i]==signs[j]) or (rate and rate<F(1,16*(m+1))):
            raise AssertionError('swap')
        rates.add(rate)
        count += 1
    if verbose:
        print('swap rates',sorted(rates))
    # Directed transition sums on a ring with all nonzero jumps allowed.
    m = 4
    n = 2*m
    signs = [(s,h) for s in (-1,1) for h in (-1,1)]*(m//2)
    s,h = zip(*signs)
    size = 2*n+1
    for tail in combinations(range(1,n),m-1):
        c = (0,)+tail
        # Aggregate unnormalized mass and two derivatives by report.
        groups = {}
        for x in range(size):
            for y in range(size):
                if x==y:
                    continue
                z = (y-x)%size
                step = min(z,size-z)-1
                direction = 1 if z<=n else -1
                g = groups.setdefault((direction,step in c),[0,0,0])
                g[0] += 1
                for j in (0,1):
                    g[j+1] += direction*signs[step][j]
        def inner(i,j):
            return sum(F(v[i]*v[j],v[0]*size*2*n) for v in groups.values())
        denom = inner(2,2)
        actual = inner(1,1)-(inner(1,2)**2/denom if denom else 0)
        expected = F(sum(s[i] for i in c),m)**2 if sum(h[i] for i in c)==0 else F(0)
        if actual!=expected:
            raise AssertionError('walk')
        count += 1
    for m in (64,80,128,256):
        for seed in range(30):
            trial(m,seed)
            count += 1
    return dict(id='NUM-DISCOVERY-084',kind='research',status='passed',cases_checked=count,
                description='Span discovery, swap symmetries, direction reports and bounded-noise recovery')


if __name__ == '__main__':
    print(check84(True))
