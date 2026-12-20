"""Round 56 exact small cases. Standard library only."""
from fractions import Fraction as F
from itertools import product,combinations,permutations
from math import comb,isqrt,prod
from random import Random


def need(x):
    if not x:
        raise AssertionError('round 56 discrepancy')


def collision():
    for n in range(1,11):
        seen = {}
        for a,b in product(range(n+1),repeat=2):
            c=n-a-2*b
            if c<a:
                continue
            key = (max(a,b,c),a*a+2*b*b+c*c)
            if key in seen and abs(a*c-b*b)!=abs(seen[key][0]*seen[key][2]-seen[key][1]**2):
                return n,seen[key],(a,b,c)
            seen[key]=(a,b,c)


def moment(p,s):
    # Coefficients of (a+b*y+b*x+c*x*y)^s, then Haar sphere moments.
    a,b,c=p
    coeff={(0,0):1}
    for _ in range(s):
        new={}
        for (i,j),v in coeff.items():
            for x,y,z in [(0,0,a),(0,1,b),(1,0,b),(1,1,c)]:
                w=(i+x,j+y)
                new[w]=new.get(w,0)+v*z
        coeff=new
    return sum(F(v*v,comb(s,i)*comb(s,j)) for (i,j),v in coeff.items())/((s+1)**2*(a+2*b+c)**(2*s))


def pair_score(p,S):
    # Compare eigenvalues using disjoint rational intervals of width 10^-8.
    best=(0,0)
    for fixed in (0,1):
        m=[v for idx,v in zip(product((0,1),repeat=3),p)
           if idx[3-sum(S)]==fixed]
        a,b,c,d=m
        t=sum(x*x for x in m)
        delta=t*t-4*(a*d-b*c)**2
        score=t*10**8+isqrt(delta*10**16)
        best=max(best,(score,fixed))
    return best


def optimize():
    # Search all small integer laws and retain the largest certified greedy loss.
    best = None
    for p in product(range(4),repeat=8):
        if not 0<sum(p)<=16:
            continue
        singles=[max(p[i]**2+p[i^bit]**2 for i in range(8)) for bit in (4,2,1)]
        if singles.count(max(singles))!=1:
            continue
        first=singles.index(max(singles))
        scores={S:pair_score(p,S) for S in combinations(range(3),2)}
        top=max(scores,key=scores.get)
        greedy=max(scores[S][0] for S in scores if first in S)
        if scores[top][0]>greedy+1:
            candidate=(F(scores[top][0],greedy+1),p,first,top,scores[top][1])
            if best is None or candidate[0]>best[0]:
                best=candidate
    return best


def det(rows):
    n=len(rows)
    return sum((-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])*
               prod(row[j] for row,j in zip(rows,p)) for p in permutations(range(n)))


def witness(oracle,n,d,seed):
    # Search by number of repeated-vector runs. Positive answers are exact.
    rng=Random(seed)
    for r in range(1,n+1):
        for cuts in combinations(range(1,n),r-1):
            lengths=[b-a for a,b in zip((0,)+cuts,cuts+(n,))]
            for _ in range(2):
                vecs=[[rng.randrange(-64,65) for _ in range(d)] for _ in range(r)]
                value=oracle([v for v,l in zip(vecs,lengths) for _ in range(l)])
                if value:
                    return lengths,vecs,value


def common(oracle,n,d,seed):
    rng=Random(seed)
    for r in range(1,d+1):
        for _ in range(2):
            basis=[[rng.randrange(-64,65) for _ in range(d)] for _ in range(r)]
            args=[]
            for _ in range(n):
                weights=[rng.randrange(-64,65) for _ in range(r)]
                args.append([sum(x*y for x,y in zip(weights,col)) for col in zip(*basis)])
            value=oracle(args)
            if value:
                return r,value


def check56(verbose=False):
    a=collision()
    need(a==(10,(0,3,4),(1,4,1)))
    if verbose:
        print('collision',a)
    for s in (1,2,4,8,16,32,40):
        for p in a[1:]:
            m=moment(p,s)
            # Independent check via complete symmetric polynomial in eigenvalues of P P^T.
            x,y,z=p
            tr=F(x*x+2*y*y+z*z,100)
            de=F((x*z-y*y)**2,10000)
            old,cur=0,1
            for _ in range(s):
                old,cur=cur,tr*cur-de*old
            need(m==cur/(s+1)**2)
            if verbose and s>=8:
                print('copies',s,p,'lower and upper',float(m)**(.5/s),float(cur)**(.5/s))
    need(moment(a[1],40)>41**2*moment(a[2],40))
    for s in range(1,7):
        lower=F(s+1,s)*moment(a[1],s)/moment(a[1],s-1)
        upper=(s+1)**2*moment(a[2],s)
        need((lower**s>upper)==(s==6))
        if verbose:
            print('sharper comparison',s,float(lower)**.5,float(upper)**(.5/s))
    p=(0,0,0,3,3,2,2,3)
    need(pair_score(p,(1,2))==(50*10**8,1))
    for S in [(0,2),(0,1)]:
        need(pair_score(p,S)[0]==22*10**8+isqrt(340*10**16))
    if verbose:
        result=optimize()
        need(result[1:]==(p,0,(1,2),1))
        print('resource search',result)
    for d in (2,3,4):
        for j,oracle in enumerate((lambda x:det(x[::2])*det(x[1::2]),
                                   lambda x:det(x[:d])*det(x[d:]))):
            need(common(oracle,2*d,d,561)[0]==d)
            lengths,vecs,value=witness(oracle,2*d,d,56)
            need(len(lengths)==(d if j==0 else 2*d-1))
            need(oracle([v for v,l in zip(vecs,lengths) for _ in range(l)])==value!=0)
            if verbose:
                print('dimension',d,'runs',lengths,'witness value',value)
    # PR correlations for a two-bit random access task.
    for x,y,a in product(range(2),repeat=3):
        pairs=[(u,u^(a&(x^y))) for u in range(2)]
        need(all(sorted(p[j] for p in pairs)==[0,1] for j in (0,1)))
        need(all((x^u^v)==(x,y)[a] for u,v in pairs))
    return dict(id='NUM-BRIDGE-056',kind='research',status='passed',cases_checked=45,
                description='Moment collision, replica recurrence, placements, run witnesses and PR cases')


if __name__ == '__main__':
    print(check56(True))
