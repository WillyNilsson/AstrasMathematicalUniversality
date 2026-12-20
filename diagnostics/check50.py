"""Round 50, exact tensor and stochastic realization checks."""
from fractions import Fraction as F
from itertools import permutations, combinations
from math import comb


def need(x):
    if not x:
        raise AssertionError("round 50 discrepancy")


def alt(w):
    if len(set(w)) < len(w):
        return 0
    return (-1)**sum(x>y for i,x in enumerate(w) for y in w[i+1:])


def coeff(w,m):
    if len(w)==m:
        return alt(w)
    return alt(w[:-1])*int(w[-1]==0)-int(w[0]==0)*alt(w[1:])


def basis(rows):
    # Sparse list of independent normalized row functions, indexed by pivots.
    B = {}
    for row in rows:
        v = row.copy()
        for p,b in B.items():
            a = v.get(p,0)
            if a:
                for j,x in b.items():
                    v[j] = v.get(j,0)-a*x
                    if not v[j]:
                        del v[j]
        if v:
            p = min(v)
            B[p] = {j:F(x,v[p]) for j,x in v.items()}
    return B


def coords(row,B):
    v = row.copy()
    out = []
    for p,b in B.items():
        a = v.get(p,0)
        out.append(a)
        for j,x in b.items():
            v[j] = v.get(j,0)-a*x
    need(not any(v.values()))
    return out


def layers(k):
    m = k-1
    n = m + int(m%4 in (0,1))
    T = {}
    for w in permutations(range(m)):
        for v in ([w] if n==m else [w+(0,),(0,)+w]):
            if coeff(v,m):
                T[v] = coeff(v,m)
    need(all(T.get(w[::-1])==-x for w,x in T.items()))
    L = [{():T}]
    for j in range(1,n):
        rows = {}
        for w,x in T.items():
            rows.setdefault(w[:j],{})[w[j:]] = x
        L.append(basis(rows.values()))
    ranks = list(map(len,L))+[1]
    expected = [comb(n,j) for j in range(n+1)]
    if n>m:
        expected[1] -= 1
        expected[-2] -= 1
    need(ranks==expected)
    return L,T


def mv(v,M):
    return [sum(x*y for x,y in zip(v,col) if x and y) for col in zip(*M)]


def check_model(k,L,T):
    n = len(L)
    d = sum(map(len,L))
    offsets = [sum(map(len,L[:j])) for j in range(n)]
    B = [[[0]*d for _ in range(d)] for _ in range(k)]
    for j,space in enumerate(L):
        for i,row in enumerate(space.values()):
            for a in range(k-1):
                tail = {w[1:]:x for w,x in row.items() if w[0]==a}
                v = coords(tail,L[j+1]) if j+1<n else [tail.get((),0)]
                for h,x in enumerate(v):
                    r,c = offsets[j]+i,offsets[(j+1)%n]+h
                    B[a][r][c] = x
                    B[-1][r][c] -= x
    # Rational basis maps initial column to ones and initial row to uniform.
    S = [[1]+[int(i<j)-j*int(i==j) for j in range(1,d)] for i in range(d)]
    R = [[F(x,d if j==0 else j*(j+1)) for x in row] for j,row in enumerate(zip(*S))]
    C = [[mv(mv(row,b),R) for row in S] for b in B]
    scale = 1+int(k*d*max(abs(x) for m in C for row in m for x in row))
    matrices = [[[F(1,k*d)+F(x,scale) for x in row] for row in m] for m in C]
    need(min(x for m in matrices for row in m for x in row)>0)
    need(all(sum(m[i][j] for m in matrices)==F(1,d) for i in range(d) for j in range(d)))
    for w,x in list(T.items())[:32]:
        v = [F(1,d)]*d
        for a in w:
            v = mv(v,matrices[a])
        need(sum(v)==F(1,k**n)+F(x,scale**n))
    # Check longer probabilities in physical coordinates against tilings.
    for w in (next(iter(T)),tuple(reversed(next(iter(T))))):
        v = [F(1,d)]*d
        for a in w+w:
            v = mv(v,matrices[a])
        target = [F(1)]
        for t in range(1,2*n+1):
            value = target[-1]/k
            if t>=n:
                value += target[t-n]*F(T.get((w+w)[t-n:t],0),scale**n)
            target.append(value)
        need(sum(v)==target[-1])
    # Every proper deterministic partition factors through some pair merge.
    for i,j in combinations(range(k),2):
        groups = [[i,j]]+[[h] for h in range(k) if h not in (i,j)]
        paths = [[1]+[0]*(d-1)]
        for _ in range(n):
            paths = advance(paths,B,groups)
        need(all(v[0]==0 for v in paths))


def advance(paths,B,groups):
    merged = [[[sum(B[a][i][j] for a in g) for j in range(len(B[0]))]
               for i in range(len(B[0]))] for g in groups]
    # Only the reachable span matters, so avoid enumerating all words.
    rows = (mv(v,m) for v in paths for m in merged)
    D = basis({i:x for i,x in enumerate(v) if x} for v in rows)
    return [[row.get(i,0) for i in range(len(B[0]))] for row in D.values()]


def check50(verbose=False):
    count = 0
    for k in range(3,9):
        L,T = layers(k)
        if k<=6:
            check_model(k,L,T)
            count += comb(k,2)
        count += 1
        if verbose:
            print('letters',k,'length',len(L),'ranks',list(map(len,L))+[1],
                  'states',sum(map(len,L)),'model checked',k<=6)
    return dict(id='NUM-HIER-050',kind='research',status='passed',cases_checked=count,
                description='Alternating tensor cut ranks and merged stochastic models')


if __name__ == '__main__':
    print(check50(True))
