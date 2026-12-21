"""Finite audits independent of the dimension arguments in V86."""
from fractions import Fraction as F
from itertools import combinations
from math import comb
from random import Random
if __package__:
    from .recovery85 import partitions
    from .recovery86 import delayed,first
else:
    from recovery85 import partitions
    from recovery86 import delayed,first


def alphabet(n):
    r = [2*i-n+1 for i in range(n)]
    v = [(n+1)**i for i in range(n)]
    # Center v and project off r using integer scalings.
    v = [n*x-sum(v) for x in v]
    rr = sum(x*x for x in r)
    rv = sum(x*y for x,y in zip(r,v))
    w = [rr*y-rv*x for x,y in zip(r,v)]
    ww = sum(x*x for x in w)
    count = 0
    best = F(0)
    for k in range(1,n):
        for cells in partitions(n,k):
            rows = [(r[i]-r[c[0]],w[i]-w[c[0]]) for c in cells for i in c[1:]]
            a,b = rows[0]
            rank_two = any(a*d!=b*c for c,d in rows[1:])
            # If one line remains, its direction is b*r-a*w.
            gap = F(0) if rank_two else F(b*b*rr,b*b*rr+a*a*ww)
            if k<n-1 and not rank_two:
                raise AssertionError((n,cells))
            best = max(gap,best)
            count += 1
    if not 0<best<1:
        raise AssertionError('missing separator')
    return count,best


def words(k,colors,limit):
    """Expand actual path probabilities with the common denominator removed."""
    n = len(colors)
    level = {(a,):[[int(c==a)] for c in colors] for a in set(colors)}
    for size in range(2,limit+1):
        nxt = {}
        for w,rows in level.items():
            total = list(map(sum,zip(*rows)))
            out = []
            for j in range(n):
                y = [a-b for a,b in zip(total,rows[j])]+[0]
                for i in range(n):
                    if k[i][j]:
                        for d,x in enumerate(rows[i]):
                            y[d+1] += x*k[i][j]
                out.append(y)
            for a in set(colors):
                nxt[w+(a,)] = [row if c==a else [0]*size for row,c in zip(out,colors)]
        level = nxt
        yield {w:tuple(map(sum,zip(*rows))) for w,rows in level.items()}


def temporal(k,colors):
    witness = first(k,colors)
    length = max(2,2*(len(k)-len(set(colors))))
    count = 0
    for laws in words(k,colors,length):
        for w,p in laws.items():
            rev = laws[w[::-1]]
            if p!=tuple((-1)**i*x for i,x in enumerate(rev)):
                raise AssertionError('reversal')
            order = len(witness)-1 if witness else len(w)
            if any(p[i]!=rev[i] for i in range(min(order,len(w)))):
                raise AssertionError('earlier signal')
            if w==witness and p[order]==rev[order]:
                raise AssertionError('missing witness')
            count += 1
    if witness and len(witness)>length:
        raise AssertionError('length')
    return count


def split_test():
    n = 8
    sets = [frozenset((0,)+tail) for tail in combinations(range(1,n),3)]
    def raw(c,a):
        return (2*len(c&a)-4)**2
    rates = [F(sum(raw(c,a)!=raw(c,b) for c in sets),len(sets))
             for a,b in combinations(sets,2)]
    if min(rates)<F(1,16):
        raise AssertionError('pair separation')
    return len(rates),min(rates)


def check86(verbose=False):
    count,rate = split_test()
    if verbose:
        print('minimum raw separation at eight sites',rate)
    for n in range(4,9):
        num,best = alphabet(n)
        count += num
        if verbose:
            print('sites',n,'partitions',num,'max gap',best)
        k,c = delayed(n)
        if len(first(k,c))!=2*n-4:
            raise AssertionError('extremal length')
        count += temporal(k,c)
    for channels in range(3,6):
        for hidden in (2,3):
            k,c = delayed(channels+hidden,channels)
            if len(first(k,c))!=2*hidden:
                raise AssertionError('color bound')
            count += temporal(k,c)
    rng = Random(86)
    for n in range(4,8):
        for trial in range(5):
            k = [[0]*n for _ in range(n)]
            for i,j in combinations(range(n-1),2):
                a = rng.randrange(-2,3) if trial else 0
                for u,v in ((i,j),(j,n-1),(n-1,i)):
                    k[u][v] += a
                    k[v][u] -= a
            c = [0,1]+[rng.randrange(2) for _ in range(n-2)]
            count += temporal(k,c)
            count += temporal(k,[0,1,2]+c[3:])
    return dict(id='NUM-HIERARCHY-086',kind='research',status='passed',cases_checked=count,
                description='All small alphabets, exact word polynomials and split separation')


if __name__ == '__main__':
    print(check86(True))
