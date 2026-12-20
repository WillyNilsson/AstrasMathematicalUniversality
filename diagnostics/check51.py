"""Exact checks for the delayed contrast construction. Standard library only."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, prod


def need(x):
    if not x:
        raise AssertionError("round 51 discrepancy")


def edges(k):
    first,last = (0,1),(2,3)
    if k==4:
        return [first,(0,2),(0,3),(1,3),(1,2),last]
    return [first]+[p for p in combinations(range(k),2) if p not in (first,last)]+[last]


def matrices(k,E):
    n = len(E)
    # S columns are ones followed by e_i-e_last. R=n*S^{-1}.
    S = [[1]+[int(i==j)-int(i==n-1) for j in range(n-1)] for i in range(n)]
    R = [[1]*n]+[[n*int(i==j)-1 for j in range(n)] for i in range(n-1)]
    D = 2*k*n*n
    M = [[[D//k+sum(S[i][s]*(int(a==u)-int(a==v))*R[(s+1)%n][j]
                    for s,(u,v) in enumerate(E)) for j in range(n)] for i in range(n)]
         for a in range(k)]
    need(min(x for m in M for row in m for x in row)>0)
    need(all(sum(m[i][j] for m in M)==D for i in range(n) for j in range(n)))
    return M,D


def compare(k,E,w,M,D):
    n = len(E)
    v = [1]*n
    weights = [1]
    for j,a in enumerate(w,1):
        v = [sum(x*y for x,y in zip(v,col)) for col in zip(*M[a])]
        total = D//k*weights[-1]
        if j>=n:
            total += weights[j-n]*prod(int(b==x)-int(b==y)
                                       for b,(x,y) in zip(w[j-n:j],E))
        weights.append(total)
        need(sum(v)==n**(j+1)*total)


def check51(verbose=False):
    count = 0
    for k in range(4,9):
        E = edges(k)
        n = len(E)
        need(n==comb(k,2))
        M,D = matrices(k,E)
        w = tuple(i for i,_ in E)
        for word in (w+w,w[::-1],w+(0,)+w,tuple(j for _,j in E)):
            compare(k,E,word,M,D)
            count += 1
        for pair in combinations(range(k),2):
            f = list(range(k))
            f[pair[1]] = pair[0]
            need(any(f[i]==f[j] for i,j in E))
            count += 1
        # A randomized ternary channel with non-collinear endpoint contrasts.
        Q = [(i,i*i,k*k-i-i*i) for i in range(k)]
        need(all(min(row)>=0 and sum(row)==k*k for row in Q))
        contrasts = [[a-b for a,b in zip(Q[i],Q[j])] for i,j in E]
        need(all(any(c) for c in contrasts))
        need(contrasts[0][0]*contrasts[-1][1]!=contrasts[0][1]*contrasts[-1][0])
        # Exact deterministic menu size and stochastic two-setting witness.
        bits = (k-1).bit_length()
        need(2**(bits-1)<k<=2**bits)
        need(all(any((i>>h&1)!=(j>>h&1) for h in range(bits)) for i,j in E))
        schedule = [[int(i==0) for i in range(k)]] + [list(range(k)) for _ in E[1:]]
        def hit(pairs):
            return prod(row[i]-row[j] for row,(i,j) in zip(schedule,pairs))
        need(hit(E)!=0 and hit(E[::-1])==0)
        codes = list(range(k))
        if k>4:
            codes[3],codes[4] = codes[4],codes[3]
        rows = [[(i>>h)&1 for i in codes] for h in range(bits)]
        schedule = [next(row for row in rows if row[i]!=row[j]) for i,j in E]
        need(hit(E)!=0 and hit(E[::-1])==0)
        count += 4
        if k>=5:
            for t in (F(0),F(1,10),F(1,2),F(1)):
                rows = [[F(int(i==j)) for j in range(k-1)] for i in range(k-1)]
                rows.append([1-t,t]+[F(0)]*(k-3))
                distances = [sum(abs(x-y) for x,y in zip(rows[i],rows[j]))/2
                             for i,j in E]
                need(prod(distances)==t*(1-t))
                count += 1
        if verbose:
            print('letters',k,'states and delay',n,'settings',bits,'scale denominator',D)
    # Completely enumerate the deterministic four-letter ternary channels.
    for f in product(range(3),repeat=4):
        need(prod(int(f[i]!=f[j]) for i,j in edges(4))==0)
        count += 1
    return dict(id='NUM-DELAY-051',kind='research',status='passed',cases_checked=count,
                description='Delayed contrast models, channel products and resolution checks')


if __name__ == '__main__':
    print(check51(True))
