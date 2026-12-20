"""Round 66 exact checks and terminal parity decision trees."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt
from random import Random
if __package__:
    from .check64 import constraints, solve
else:
    from check64 import constraints, solve


def bound(m,d):
    n = 1 << d
    return (m+isqrt(m*(n-m)//(n-1)))//2


def terminal(points,d):
    if len(points)<2:
        return 0
    best = min((abs(sum(1-2*((q&x).bit_count()%2) for x in points)),q)
               for q in range(1,1<<d))[1]
    left,right = [],[]
    pivot = best.bit_length()-1
    for x in points:
        reduced = (x & ((1<<pivot)-1)) | ((x>>(pivot+1))<<pivot)
        (left if (x&best).bit_count()%2 else right).append(reduced)
    return 1+max(terminal(s,d-1) for s in (left,right))


def certificate(verbose):
    m = comb(100,50)//2
    if not 2**95<m<=2**96:
        raise AssertionError('counting bound')
    tail = []
    for d in range(98,7,-1):
        m = bound(m,d)
        if d<=15:
            tail.append(m)
    if m!=30:
        raise AssertionError(tail)
    for d,cap,bad in [(7,30,[30]),(6,16,[15,16]),(5,8,[8]),(4,4,[]),(3,2,[])]:
        exceptions = [s for s in range(2,cap+1) if bound(s,d)>2**(d-3)]
        if exceptions!=bad:
            raise AssertionError(exceptions)
    # Minimum possible squared Walsh sums under each forbidden-split hypothesis.
    for d,m,lower in [(7,30,30**2+63*36+64*16),
                      (6,16,16**2+7*64+24*16+32*4),
                      (5,8,8**2+15*16+16*4)]:
        if lower<=m*(1<<d):
            raise AssertionError('energy gap')
        if verbose:
            print('dimension',d,'size',m,'forbidden minimum',lower,'available',m*(1<<d))
    # Reverse capacity, independent of the forward recurrence.
    cap = 30
    for d in range(8,99):
        lo,hi = cap,2*cap+1
        while hi-lo>1:
            s = (lo+hi)//2
            if (s*(2**d-s) < (2*cap+2-s)**2*(2**d-1)):
                lo = s
            else:
                hi = s
        cap = lo
    if cap<comb(100,50)//2:
        raise AssertionError('capacity')
    if verbose:
        print('last forward sizes',tail,'reverse capacity',cap)


def feasible(transports):
    basis = solve([r for h in set(transports) for r in constraints(h)])
    # G=(a,b,c) is definite up to sign iff ac-b^2>0. Test whether
    # minus the restricted quadratic form is positive semidefinite.
    def q(v):
        return v[0]*v[2]-v[1]**2
    if len(basis)==3 or any(q(v)>0 for v in basis):
        return True
    if len(basis)<2:
        return False
    a,b = basis
    cross = q(tuple(x+y for x,y in zip(a,b)))-q(a)-q(b)
    return cross**2>4*q(a)*q(b)


def isolate(items,ok):
    # Find a minimal infeasible subset via critical prefixes.
    selected = []
    pool = list(range(len(items)))
    def good(k):
        return ok([items[i] for i in selected+pool[:k]])
    if good(len(pool)):
        return []
    while good(0):
        lo,hi = 0,len(pool)
        while hi-lo>1:
            mid = (lo+hi)//2
            if good(mid):
                lo = mid
            else:
                hi = mid
        selected.append(pool[hi-1])
        pool = pool[:hi-1]
    return selected


def fisher(p,dp,labels):
    def score(indices):
        mass = sum(p[i] for i in indices)
        return sum(dp[i] for i in indices)/mass
    fine = sum(F(x*x,w) for x,w in zip(dp,p))
    coarse = loss = 0
    for label in set(labels):
        indices = [i for i,a in enumerate(labels) if a==label]
        mean = score(indices)
        coarse += sum(p[i] for i in indices)*mean**2
        loss += sum(p[i]*(dp[i]/p[i]-mean)**2 for i in indices)
    return fine,coarse,loss


def check66(verbose=False):
    rng = Random(66)
    certificate(verbose)
    count = 1
    for d,m in [(7,30),(6,16),(5,8)]:
        for _ in range(100):
            pts = rng.sample(range(1<<d),m)
            if terminal(pts,d)>d-2:
                raise AssertionError('terminal depth')
            count += 1
    # All quadratic functions on five bits with constant coefficient 1.
    masks = [sum(1<<x for x in range(32) if x>>i&1) for i in range(5)]
    masks += [x&y for x,y in combinations(masks,2)]
    val = (1<<32)-1
    minimum = 32
    for j in range(1<<len(masks)):
        if j:
            val ^= masks[(j&-j).bit_length()-1]
        minimum = min(minimum,val.bit_count())
    if minimum!=8:
        raise AssertionError('quadratic support')
    count += 1
    a = ((1,0),(0,-1))
    b = ((0,1),(1,0))
    c = ((F(5,7),F(4,7)),(F(6,7),F(-5,7)))
    eye = ((1,0),(0,1))
    shear = ((1,0),(1,1))
    for loops in ([a,b,c],[a,shear,b,c],[a,b],[shear]):
        for _ in range(8):
            items = [eye]*(4096-len(loops))+loops
            rng.shuffle(items)
            calls = []
            def ok(ts):
                calls.append(len(ts))
                return feasible(ts)
            core = [items[i] for i in isolate(items,ok)]
            if (not core)!=feasible(loops) or (core and feasible(core)):
                raise AssertionError('core')
            if any(not feasible(core[:i]+core[i+1:]) for i in range(len(core))):
                raise AssertionError('redundancy')
            if len(calls)>41:
                raise AssertionError('call budget')
            if verbose and _==0:
                print('loops',len(items),'core',len(core),'calls',len(calls))
            count += 1
    for cap in range(1,21):
        for a,b,c in product(range(1,16),range(-3,4),range(1,16)):
            if (a+c)**2*cap>(cap+1)**2*(a*c-b*b):
                continue
            if F(a*a,a*c-b*b)<F(1,cap):
                raise AssertionError('shear')
        count += 1
    p = [F(1,4)]*4
    for a,b,c in product(range(-3,4),repeat=3):
        dp = [F(x,8) for x in [a,b,c,-a-b-c]]
        f,g,l = fisher(p,dp,[0,0,1,1])
        if f!=g+l or (l==0)!=(dp[0]==dp[1] and dp[2]==dp[3]):
            raise AssertionError('Fisher loss')
        count += 1
    return dict(id='NUM-ADAPT-066',kind='research',status='passed',cases_checked=count,
                description='Parity certificate, terminal trees, conflicts, shear and Fisher loss')


if __name__ == '__main__':
    print(check66(True))
