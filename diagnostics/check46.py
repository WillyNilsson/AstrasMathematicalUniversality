"""Exact rank checks for first differences in stationary positive sensors."""
from fractions import Fraction as F
from itertools import product


def need(x):
    if not x:
        raise AssertionError('round 46 discrepancy')


def rank(rows):
    basis = {}
    for row in rows:
        v = list(row)
        for i,b in basis.items():
            if v[i]:
                v = [x-v[i]*y for x,y in zip(v,b)]
        if any(v):
            j = next(i for i,x in enumerate(v) if x)
            basis[j] = [F(x,v[j]) for x in v]
    return len(basis)


def profile(g,k,n):
    flat = [g[w] for w in product(range(k), repeat=n)]
    def cut(j):
        c = k**(n-j)
        return rank([flat[i:i+c] for i in range(0,len(flat),c)])
    return [cut(j) for j in range(n+1)]


def sensor(d,k,edges):
    # Edge labels in the orthogonal basis are contrasts e_label - e_last.
    S = [[1]+[int(i<j)-j*int(i==j) for j in range(1,d)] for i in range(d)]
    base = 1+len(edges)*d*d
    M = [[[base+sum(S[i][s]*S[j][t]*(int(b==a)-int(b==k-1))
                     for s,t,a in edges) for j in range(d)] for i in range(d)] for b in range(k)]
    need(min(x for m in M for row in m for x in row)>0)
    need(all(sum(m[i][j] for m in M)==base*k for i in range(d) for j in range(d)))
    return M


def verify(d,k,edges,expected):
    M = sensor(d,k,edges)
    paths = {():(1,)*d}
    for n in range(1,len(expected)):
        paths = {w+(a,):tuple(sum(x*y for x,y in zip(v,col)) for col in zip(*m))
                 for w,v in paths.items() for a,m in enumerate(M)}
        g = {w:sum(v)-sum(paths[w[::-1]]) for w,v in paths.items()}
        if n<len(expected)-1:
            need(not any(g.values()))
    need(profile(g,k,n)==expected)


def check46():
    cases = 0
    for h in (0,1,2):
        stem = [(i,j,0) for a in range(h) for i,j in [(a,a+1),(a+1,a)]]
        for c in (2,3,4):
            cycle = [(h+i,h+(i+1)%c,int(i==c-1)) for i in range(c)]
            verify(h+c,3,stem+cycle,[1]*(h+1)+[2]*(c-1)+[1]*(h+1))
            cases += 1
        if h<2:
            leaves = [(h,h+1,0),(h+1,h,1),(h,h+2,2),(h+2,h,3)]
            verify(h+3,5,stem+leaves,[1]*(h+1)+[4]+[1]*(h+1))
            cases += 1
    # Duplicate one internal chain vertex with a different two-edge contrast.
    for h in (2,3):
        for j in range(1,h):
            chain = [(a,a+1,0) for a in range(h)]+[(j-1,h+2,1),(h+2,j+1,1)]
            stem = chain+[(b,a,c) for a,b,c in chain]
            expected = [1]*(2*h+3)
            expected[j] = expected[-1-j] = expected[h+1] = 2
            verify(h+3,3,stem+[(h,h+1,0),(h+1,h,1)],expected)
            cases += 1
    # Central four-symbol table in the small-signal example.
    M = sensor(3,5,[(0,1,0),(1,0,1),(0,2,2),(2,0,3)])
    for scale in (1,10,100):
        paths = {():(1,)*3}
        for n in range(1,5):
            mats = [[[x+37*(scale-1) for x in row] for row in m] for m in M]
            paths = {w+(a,):tuple(sum(x*y for x,y in zip(v,col)) for col in zip(*m))
                     for w,v in paths.items() for a,m in enumerate(mats)}
            if n==2:
                pair = {w:sum(v)-sum(paths[w[::-1]]) for w,v in paths.items()}
        g = {w:sum(v)-sum(paths[w[::-1]]) for w,v in paths.items()}
        need(rank([[pair[i,j] for j in range(5)] for i in range(5)])==4)
        need(all(sum(g[a,i,j,b] for a,b in product(range(5),repeat=2))
                 ==pair[i,j]*(37*scale*15)**2 for i,j in pair))
        need(profile(g,5,4)[2]>=4)
        cases += 1
    # Twisted reversal with bit complement, one-state Bernoulli(2/3).
    need(profile({(0,):-1,(1,):1},2,1)==[1,1])
    return dict(id='NUM-CUT-046',kind='research',status='passed',
                cases_checked=cases+1,description='Exact first-gap profiles and twisted reversal')


if __name__ == '__main__':
    print(check46())
