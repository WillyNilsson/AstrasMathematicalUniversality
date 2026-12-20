"""Small exact checks for round 52. Python standard library only."""
from fractions import Fraction as F
from itertools import product, combinations
from math import comb


def need(x):
    if not x:
        raise AssertionError('round 52 discrepancy')


def sign(w):
    if len(set(w))<len(w):
        return 0
    return (-1)**sum(x>y for i,x in enumerate(w) for y in w[i+1:])


def block_minors():
    count = 0
    for m in range(2,8):
        for s in range(1,m+1):
            for t in range(1,m+1):
                c = s+t-m
                if c<0:
                    continue
                # Explicit overlap example with both groups forced to span s,t:
                # determinant of m slots times determinants on s,t local slots.
                common = tuple(range(c))
                labels = set(range(c,m))
                parts = list(combinations(sorted(labels),s-c))
                need(len(parts)==comb(m-c,s-c))
                for i,I in enumerate(parts):
                    for j,J in enumerate(parts):
                        left = common+I
                        right = common+tuple(sorted(labels-set(J)))
                        # Local determinants evaluated on Vandermonde vectors.
                        def vand(v):
                            z = 1
                            for b,a in enumerate(v):
                                for p in v[:b]:
                                    z *= a-p
                            return z
                        val = sign(left+right[c:])*vand(left)*vand(right)
                        need(bool(val)==(i==j))
                need(len(parts)>=2**min(m-s,m-t))
                count += 1
    return count


def covers():
    cases = 0
    for k in range(4,21):
        for b in range(1,(k-1)//2+1):
            groups = [set(range(i,min(i+b,k))) for i in range(0,k,b)]
            blocks = [x|y for x,y in combinations(groups,2)]
            need(all(any(i in B and j in B for B in blocks) for i,j in combinations(range(k),2)))
            L = sum(len(B)-1 for B in blocks)
            need(L==(len(groups)-1)*k-comb(len(groups),2))
            if b==1:
                need(L==comb(k,2))
            cases += 1
    return cases


def g(n):
    return F(sum(comb(n,i)*abs(n-2*i) for i in range(n+1)),2**n)


def feedback():
    cases = 0
    for N in range(1,5):
        words = list(product((-1,1),repeat=N))
        best = 0
        # Complementing the payload bit leaves the score unchanged.
        for tail in product((-1,1),repeat=len(words)-1):
            signs = (1,)+tail
            score = sum(abs(sum(s*w[i] for s,w in zip(signs,words))) for i in range(N))
            best = max(best,score)
        need(F(best,len(words))==g(N))
        cases += 1
    for N in range(1,65):
        values = [g(i) for i in range(N+1)]
        dp = [g(i) for i in range(N+1)]
        for M in range(1,min(8,N)+1):
            need(dp[N]**2<=M*N)
            if M==N:
                need(dp[N]==N)
            dp = [max(dp[i-j]+values[j] for j in range(i+1)) for i in range(N+1)]
            cases += 1
    return cases


def check52(verbose=False):
    results = [block_minors(),covers(),feedback()]
    if verbose:
        print('split examples, covers, feedback cases',results)
        for N in [4,16,256,1024]:
            print('N',N,'fixed TV',float(g(N)/N),'feedback TV',1)
    return dict(id='NUM-SPAN-052',kind='research',status='passed',cases_checked=sum(results),
                description='Split minors, pair covers, and binary feedback advantage')


if __name__ == '__main__':
    print(check52(True))
