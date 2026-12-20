"""Exact checks for round 55. Python standard library only."""
from fractions import Fraction as Q
from itertools import product, permutations
from math import prod
from collections import Counter


def need(x):
    if not x:
        raise AssertionError('round 55 discrepancy')


def sign(w):
    return (-1)**sum(x>y for i,x in enumerate(w) for y in w[i+1:])


def rank(rows):
    basis = {}
    for row in rows:
        v = list(row)
        for i,b in basis.items():
            if v[i]:
                v = [x-v[i]*y for x,y in zip(v,b)]
        if any(v):
            j = next(i for i,x in enumerate(v) if x)
            basis[j] = [Q(x,v[j]) for x in v]
    return len(basis)


def cycles(p):
    seen = set()
    c = 0
    for i in p:
        if i not in seen:
            c += 1
            while i not in seen:
                seen.add(i)
                i = p[i]
    return c


def tensors():
    # Dimension three. The outside slots retain the basis, center swaps 0 and 2.
    words = list(product(range(3),repeat=3))
    def det(w):
        return sign(w) if len(set(w))==3 else 0
    original = {w:det(w) for w in words}
    changed = {w:det((w[0],2-w[1],w[2])) for w in words}
    for G in (original,changed):
        need(all(G[w]==-G[w[::-1]] for w in words))
        for j in (1,2):
            rows = [[G[x+y] for y in product(range(3),repeat=3-j)]
                    for x in product(range(3),repeat=j)]
            need(rank(rows)==3)
    need(original[0,0,1]==0 and changed[0,0,1]!=0)
    # P_G(r) = sum over slot permutations of contractions weighted by cycles.
    def moment(G,r):
        return sum(r**cycles(p)*sum(G[w]*G[tuple(w[i] for i in p)] for w in words)
                   for p in permutations(range(3)))
    need([moment(original,r)>0 for r in (1,2,3)]==[False,False,True])
    need([moment(changed,r)>0 for r in (1,2,3)]==[False,True,True])
    # Determinant moment against the falling factorial formula.
    for m in range(2,8):
        hist = Counter()
        for p in permutations(range(m)):
            hist[cycles(p)] += sign(p)
        for r in range(1,m+2):
            need(sum(x*r**i for i,x in hist.items())==prod(r-j for j in range(m)))
    return 8


def discrete():
    # Directly enumerate two binary encoders, granting the decoder the address.
    signals = list(product((-1,1),repeat=2))
    rules = [(1,)+w for w in product((-1,1),repeat=3)]
    masses = [(x,y,z,8-x-y-z) for x,y,z in product(range(9),repeat=3) if x+y+z<=8]
    addresses = list(product(range(2),repeat=2))
    scores = []
    for f,g in product(rules,repeat=2):
        terms = []
        for i,j in addresses:
            counts = Counter()
            for u,v in product(range(4),repeat=2):
                counts[f[u],g[v]] += signals[u][i]*signals[v][j]
            terms.append(sum(abs(x) for x in counts.values()))
        scores.append(terms)
    for p in masses:
        need(max(sum(x*y for x,y in zip(p,s)) for s in scores)==16*max(p))
    return len(masses)


def bell():
    # Real Bell state. Compute <Phi|M tensor N|Phi> directly from entries.
    Z = ((1,0),(0,-1))
    X = ((0,1),(1,0))
    def response(v,x):
        M = [[v[0]*x[0]*Z[i][j]+v[1]*x[1]*X[i][j] for j in range(2)] for i in range(2)]
        need(all(sum(M[i][k]*M[k][j] for k in range(2))==int(i==j)
                 for i,j in product(range(2),repeat=2)))
        return M
    def corr(M,N):
        return sum(M[i][j]*N[i][j] for i,j in product(range(2),repeat=2))/Q(2)
    vectors = [(Q(1),Q(0)),(Q(0),Q(1)),(Q(3,5),Q(4,5)),(Q(5,13),Q(12,13))]
    signals = list(product((-1,1),repeat=2))
    for u,v in product(vectors,repeat=2):
        for i,j in product(range(2),repeat=2):
            bias = sum(x[i]*y[j]*corr(response(u,x),(Z,X)[i])*corr(response(v,y),(Z,X)[j])
                       for x,y in product(signals,repeat=2))/16
            need(bias==u[i]*v[j])
    return 64


def check55(verbose=False):
    sizes = [tensors(),discrete(),bell()]
    if verbose:
        print('tensor families, address laws, Bell correlations',sizes)
        for h in (1,2,4,10,20):
            print(h,'classical accuracy', (1+2**(-h))/2,
                  'entangled accuracy',(1+2**(-h/2))/2)
    return dict(id='NUM-ALIGN-055',kind='research',status='passed',cases_checked=sum(sizes),
                description='Permutation moments, distributed parity and Bell strategies')


if __name__ == '__main__':
    print(check55(True))
