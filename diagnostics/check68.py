"""Round 68. Standard library only, independent of the NumPy executable."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from math import comb,isqrt
from random import Random


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def remove(x,u):
    return [v-F(dot(x,u),dot(u,u))*w for v,w in zip(x,u)]


def data(rng,d):
    while True:
        x,u,h = [[rng.randrange(-5,6) for _ in range(d)] for _ in range(3)]
        if any(u) and any(h) and any(remove(u,h)):
            break
    r = remove(x,u)
    z = remove(remove(x,h),remove(u,h))
    return (x,u,h),dot(r,r)-dot(z,z),F(dot(r,h)**2,dot(h,h))


pairs = list(combinations_with_replacement(range(3),2))
monomials = [()] + [(i,) for i in range(6)] + list(combinations_with_replacement(range(6),2))


def features(row):
    vectors,a,b = row
    g = [dot(vectors[i],vectors[j]) for i,j in pairs]
    m = [1]+g+[g[i]*g[j] for i,j in monomials[7:]]
    return [x*y for x in (a,b) for y in m]


def discover(rows):
    # Search all relations with at most three terms and unit signs.
    cols = list(zip(*(features(row) for row in rows)))
    for size in (1,2,3):
        hits = []
        for indices in combinations(range(len(cols)),size):
            for signs in product((1,-1),repeat=size-1):
                terms = list(zip(indices,(1,)+signs))
                if all(sum(s*cols[i][j] for i,s in terms)==0 for j in range(len(rows))):
                    hits.append(terms)
        if hits:
            return hits
    raise AssertionError('no relation')


def label(i):
    names = ['xuh'[a]+'xuh'[b] for a,b in pairs]
    return '*'.join(['AB'[i//28]]+[names[t] for t in monomials[i%28]])


def cap_check():
    m = comb(1000,500)//2
    if (m-1).bit_length()!=994:
        raise AssertionError('counting')
    row = [1]
    peaks = []
    for r in range(2,982):
        row = [x+y for x,y in zip(row+[0],[0]+row)]
        peaks.append(max(x-y for x,y in zip(row+[0],[0]+row)))
    for b in reversed(peaks):
        m = (m+isqrt((1<<18)*b*b)+(b+3)//4)//2
    if m!=16388:
        raise AssertionError(m)
    for d in range(18,6,-1):
        m = (m+isqrt(m*((1<<d)-m)//((1<<d)-1)))//2
    if m!=8 or 64+31*16+32*4<=64*8:
        raise AssertionError('suffix')


def check68(verbose=False):
    cap_check()
    rng = Random(68)
    hits = discover([data(rng,4) for _ in range(12)])
    if len(hits)!=1:
        raise AssertionError(hits)
    terms = hits[0]
    if verbose:
        print('unique relation',[(s,label(i)) for i,s in terms])
    count = 2
    for d in (2,3,5,8,12):
        for _ in range(100):
            row = data(rng,d)
            v = features(row)
            if sum(s*v[i] for i,s in terms)!=0:
                raise AssertionError('transfer')
            count += 1
    # In a principal plane the commutator is determined by the off-diagonal.
    for p,q in product(range(1,21),repeat=2):
        t = F(p*p,p*p+q*q)
        c = F(p*q,p*p+q*q)
        for a,b in [(p,q),(q,p)]:
            delta = 1-F(b*b,a*a+b*b)
            if delta*(1-delta)!=c*c:
                raise AssertionError('branch')
        if not t*(1-t)==c*c:
            raise AssertionError('product')
        count += 1
    directions = [(1,0),(F(3,5),F(4,5)),(F(3,5),F(-4,5))]
    weights = [F(7,16),F(25,32),F(25,32)]
    for a,b,c in product(range(1,10),range(-3,4),range(1,10)):
        if a*c<=b*b:
            continue
        vals = [a*x*x+2*b*x*y+c*y*y for x,y in directions]
        if dot(vals,weights)!=a+c or max(vals)**2<a*c-b*b:
            raise AssertionError('frame')
        count += 1
    return dict(id='NUM-BRANCH-068',kind='research',status='passed',cases_checked=count,
                description='1000-slot cap, relation synthesis, commutator branches and planar shears')


if __name__ == '__main__':
    print(check68(True))
