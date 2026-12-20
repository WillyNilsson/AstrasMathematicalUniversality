"""Round 64 exact checks. Python standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random
if __package__:
    from .check61 import kernel
    from .check63 import cp_order
else:
    from check61 import kernel
    from check63 import cp_order


def solve(rows):
    return [tuple(x.get(i,0) for i in range(3))
            for x in kernel([dict(enumerate(r)) for r in rows],3)]


def definite(x):
    a,b,c = x
    return a*c>b*b


def form(x,y):
    a,b = x
    u,v = y
    return (a*u,a*v+b*u,b*v)


def constraints(h):
    x,y = h
    return [[v-int(i==j) for j,v in enumerate(row)]
            for i,row in enumerate((form(x,x),form(x,y),form(y,y)))]


def verify_minimal(groups):
    if solve(sum(groups,[])):
        raise AssertionError('expected zero common form')
    witnesses = []
    for omit in range(len(groups)):
        basis = solve(sum(groups[:omit]+groups[omit+1:],[]))
        if len(basis)!=1 or not definite(basis[0]):
            raise AssertionError(basis)
        witnesses.append(tuple(F(t,basis[0][0]) for t in basis[0]))
    return witnesses


def recover(n,query):
    # Promise: equal halves, each contributes an even-parity indicator.
    tags = [0]+[int(query((0,i))==0) for i in range(1,n-1)]
    tags.append(n//2-sum(tags))
    if tags[-1] not in (0,1):
        raise ValueError('inconsistent balance')
    return tags


def factors(tags):
    vec = ((1,1),(1,-1))
    return [[vec[bits[i]] for i in tags] for bits in product(range(2),repeat=2)]


def observe(tags,s):
    return 4*int(len(s)%2==0 and sum(tags[i] for i in s)%2==0)


def circle(t):
    return ((1-t*t)/(1+t*t),2*t/(1+t*t))


def check64(verbose=False):
    a = ((1,0),(0,-1))
    b = ((0,1),(1,0))
    c = ((F(5,7),F(4,7)),(F(6,7),F(-5,7)))
    loops = verify_minimal([constraints(h) for h in (a,b,c)])
    vectors = [(1,0),(0,1),(F(3,5),F(4,5)),(F(4,5),F(-3,5)*F(11,10))]
    lengths = [form(v,v) for v in vectors]
    # Compare each triple against its own first length.
    maps = []
    for t in combinations(lengths,3):
        basis = solve([[x-y for x,y in zip(r,t[0])] for r in t[1:]])
        if len(basis)!=1 or not definite(basis[0]):
            raise AssertionError(basis)
        maps.append(tuple(F(u,basis[0][0]) for u in basis[0]))
    if solve([[x-y for x,y in zip(r,lengths[0])] for r in lengths[1:]]):
        raise AssertionError('expected impossible length calibration')
    if verbose:
        print('loop pair witnesses',loops)
        print('embedding triple witnesses',maps)
    count = 9
    for n in range(4,15,2):
        for subset in combinations(range(1,n),n//2):
            tags = [int(i in subset) for i in range(n)]
            if recover(n,lambda s:observe(tags,s))!=tags:
                raise AssertionError('partition')
            count += 1
    if verbose:
        print('through balanced partitions',count)
    rng = Random(64)
    tags = [0,1]*50
    rng.shuffle(tags)
    calls = []
    def query(s):
        calls.append(s)
        return observe(tags,s)
    found = recover(100,query)
    terms = factors(found)
    states,(cost,order) = cp_order(terms)
    if found!=[t^tags[0] for t in tags] or (len(calls),states,cost)!=(98,2601,199):
        raise AssertionError('large recovery')
    if sorted(order)!=list(range(100)):
        raise AssertionError('order')
    count += 1
    for _ in range(128):
        s = {i for i in range(100) if rng.randrange(2)}
        v = 0
        for term in terms:
            w = 1
            for i,x in enumerate(term):
                w *= x[int(i in s)]
            v += w
        if v!=observe(tags,s):
            raise AssertionError('held-out')
        count += 1
    if verbose:
        print('slots 100, queries',len(calls),'states',states,'cost',cost)
    for i,j in product(range(-8,9),repeat=2):
        x,y = circle(F(i,5)),circle(F(j,5))
        chord = sum((u-v)**2 for u,v in zip(x,y))
        for t in (F(1,4),F(-1,4),F(1,2),F(-1,2)):
            err = sum(((1+t)*u-v)**2 for u,v in zip(x,y))
            if err!=t*t+(1+t)*chord:
                raise AssertionError('curvature')
            count += 1
    return dict(id='NUM-GLUE-064',kind='research',status='passed',cases_checked=count,
                description='Metric conflicts, balanced recovery and sharp curved costs')


if __name__ == '__main__':
    print(check64(True))
