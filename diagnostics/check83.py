"""Finite audits of V83. Only the standard library is required."""
from fractions import Fraction as F
from itertools import combinations,product
from math import comb,prod
if __package__:
    from .recovery83 import experiment,learn,instance,contrast
else:
    from recovery83 import experiment,learn,instance,contrast


def info(s,h,c,gamma=0):
    # Direct two-cell inner products followed by scalar least squares.
    d = set(range(len(s)))-set(c)
    def means(v):
        return [F(sum(v[x] for x in cell),len(cell)) for cell in (c,d)]
    def dot(u,v):
        return sum(a*b for a,b in zip(u,v))/2
    u,v = means(s),means(h)
    denom = dot(v,v)+gamma
    return dot(u,u)-(dot(u,v)**2/denom if denom else 0)


def check83(verbose=False):
    from random import Random
    count = 0
    for m in (4,8,12):
        b = [1]*(m//2)+[-1]*(m//2)
        s,h = b+[-v for v in b],[1]*m+[-1]*m
        top = F(0)
        for bits in product(range(2),repeat=m):
            c = [i+m*v for i,v in enumerate(bits)]
            top += (-1)**sum(bits)*info(s,h,c)
            count += 1
        if top!=(-1)**(m//2)*F(comb(m,m//2),m-1):
            raise AssertionError('top degree')
        if verbose:
            print('m',m,'alternating sum',top)
    for r in range(1,7):
        m = 4*r
        s = [1]*(2*r)+[-1]*(2*r)+([1]*r+[-1]*r)*2
        h = ([1]*r+[-1]*r)*2+[1]*(2*r)+[-1]*(2*r)
        for bits in product(range(2),repeat=2*r):
            c = list(range(2*r))+[4*r+i+2*r*v for i,v in enumerate(bits)]
            z = sum(bits)-r
            if info(s,h,c)!=F(int(z==0),4) or info(s,h,c,F(1,4*m*m))!=F(1,4*(1+16*z*z)):
                raise AssertionError('middle layer')
            count += 1
    for r in range(1,41):
        nodes = [0,-1,1]+[i for i in range(-r,r+1) if i and i%2==0]
        d = {x:F(1,prod(x-y for y in nodes if y!=x)) for x in nodes}
        weights = {x:y/d[0] for x,y in d.items()}
        if sum(map(abs,weights.values()))>=4:
            raise AssertionError('dual norm')
        if any(sum(w*x**k for x,w in weights.items()) for k in range(len(nodes)-1)):
            raise AssertionError('annihilator')
        count += 1
    for r in (4,8,16,32):
        def measured(bits):
            return F(1,4*(1+16*(len(bits)-r)**2))+F(1 if 0 in bits else -1,1000)
        degree,signal = contrast(r,measured,Random(r),32)
        if degree!=2*(r//2)+2 or signal<=F(13,272)-F(1,1000):
            raise AssertionError('sampled witness')
        if verbose:
            print('r',r,'degree threshold',degree,'sampled contrast',round(float(signal),5))
        count += 1
    for m in (4,8):
        s = [1]*m+[-1]*m
        t = [1]*(m-1)+[1-m]
        h = t+[-v for v in t]
        for tail in combinations(range(1,2*m),m-1):
            c = (0,)+tail
            if info(s,h,c)!=int(c==tuple(range(m))):
                raise AssertionError('single spike')
            count += 1
    for m in (4,8,16,32,64,128):
        for seed in range(50):
            experiment(m,seed)
            count += 1
    # Compare predictions on all labelled bisections at a smaller size.
    m = 8
    s,h = instance(m,Random(83))
    u,v,_ = learn(m,lambda c:m*m*info(s,h,c),Random(183),limit=3000)
    for tail in combinations(range(1,2*m),m-1):
        c = (0,)+tail
        if info(s,h,c)!=info(u,v,c):
            raise AssertionError('profile')
        count += 1
    return dict(id='NUM-ORDER-083',kind='research',status='passed',cases_checked=count,
                description='Alternating sums, noisy sign recovery, dual bounds, rare signals and replay')


if __name__ == '__main__':
    print(check83(True))
