"""Exact finite checks for round 53. Standard library only."""
from itertools import product
from math import comb
from fractions import Fraction as Q
from collections import Counter


def need(x):
    if not x:
        raise AssertionError('round 53 discrepancy')


def split_cap(s,t,r):
    m = max(s,t)
    while m < s+t and comb(2*(m+1)-s-t,m+1-s)<=r:
        m += 1
    return m


def tree(ranks):
    n = len(ranks)+1
    C = {(i,i+1):1 for i in range(n)}
    for length in range(2,n+1):
        for i in range(n-length+1):
            j = i+length
            C[i,j] = min(split_cap(C[i,p],C[p,j],ranks[p-1])
                         for p in range(i+1,j))
    return C[0,n]


def bound(D,b):
    # delta = 1/b. Successive thresholds indexed from last split backwards.
    cap = 1
    r = Q(D*b)
    while r>=2:
        t = 0
        while comb(2*t+2,t+1)<=r:
            t += 1
        cap += t
        r *= Q(b+1,2*b)
    return cap


def dimension_floor(k):
    def possible(D):
        return min(bound(D,b) for b in range(2,17))>=k-1
    hi = 2
    while not possible(hi):
        hi *= 2
    lo = hi//2
    while lo+1<hi:
        mid = (hi+lo)//2
        if possible(mid):
            hi = mid
        else:
            lo = mid
    return hi


def blocks(h,theta):
    # Input 0 marks a boundary, 1,2 are addresses, 3..6 are sign pairs.
    for a in product(range(2),repeat=h):
        for payload in product(range(4),repeat=h):
            parity = sum((x>>i)&1 for i,x in zip(a,payload))%2
            if parity==theta:
                yield (0,)+sum(((i+1,x+3) for i,x in zip(a,payload)),())


def read(w):
    pos = w.index(0)
    h = (len(w)-1)//4
    return sum(((w[pos+2*j+2]-3)>>(w[pos+2*j+1]-1))&1 for j in range(h))%2


def experiment(h):
    rows = [list(blocks(h,b)) for b in (0,1)]
    B = 2*h+1
    for i in range(B):
        # Count independent blocks for which every payload is present.
        seen = Counter(p//B for p in range(i,i+2*B-1)
                       if p%B>0 and (p%B)%2==0)
        need(sum(v==h for v in seen.values())==1+int(i in (1,2)))
    for theta,words in enumerate(rows):
        need(len(words)==2**(3*h-1))
        for w in words:
            for i in range(B):
                need(read((w*3)[i:i+2*B-1])==theta)
    # Exhaust binary functions on each pair modulo complement.
    rules = [(0,)+r for r in product(range(2),repeat=3)]
    best = Q(0)
    for fs in product(rules,repeat=h):
        def view(w):
            return w[1::2]+tuple(f[x-3] for f,x in zip(fs,w[2::2]))
        a,b = [Counter(map(view,words)) for words in rows]
        tv = Q(sum((a-b).values()),len(rows[0]))
        best = max(best,tv)
    need(best==Q(1,2**h))
    for b in range(h+1):
        for eta in (Q(0),Q(1,4),Q(1,2)):
            laws = []
            for words in rows:
                C = Counter()
                for w in words:
                    a = tuple(x-1 for x in w[1::2])
                    signs = tuple(((x-3)>>(a[i] if i<b else 0))&1
                                  for i,x in enumerate(w[2::2]))
                    for flips in product(range(2),repeat=h):
                        u = sum(flips)
                        out = tuple(x^y for x,y in zip(signs,flips))
                        C[a,out] += eta**u*(1-eta)**(h-u)/len(words)
                laws.append(C)
            need(sum((laws[0]-laws[1]).values())==Q(1,2**(h-b))*abs(1-2*eta)**h)
    return len(rules)**h+3*(h+1)


def check53(verbose=False):
    cases = 0
    for n in range(2,25):
        ranks = [comb(n,j) for j in range(1,n)]
        need(tree(ranks)==n and tree([1]*(n-1))==1)
        need(min(bound(2**n,b) for b in range(2,9))>=n)
        cases += 2
    for h in range(1,4):
        cases += experiment(h)
    if verbose:
        for k in (64,256,1024,4096):
            print('alphabet',k,'new D floor',dimension_floor(k))
    return dict(id='NUM-TREE-053',kind='research',status='passed',cases_checked=cases,
                description='Split capacities, aligned fixed sensors and phase recovery')


if __name__ == '__main__':
    print(check53(True))
