"""Round 65. Deterministic integer and rational checks."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, isqrt


def depth_bound(m):
    while m>1:
        yield m
        m = (m+isqrt(m-1))//2


def adaptive(points,queries):
    if len(points)<2:
        return 0
    best = None
    for q in queries:
        left = [x for x in points if (x&q).bit_count()%2]
        delta = abs(2*len(left)-len(points))
        if best is None or delta<best[0]:
            best = (delta,left,q)
            if delta<=1:
                break
    delta,left,q = best
    if delta**2>=len(points):
        raise AssertionError('split bound')
    right = [x for x in points if not (x&q).bit_count()%2]
    return 1+max(adaptive(part,queries) for part in (left,right))


def distortion(h,g):
    # tr(G^-1 H^T G H) for a determinant-minus-one transport
    a,b,c = g
    x,y,z,w = h
    r = a*x*x+2*b*x*z+c*z*z
    s = a*x*y+b*(x*w+y*z)+c*z*w
    t = a*y*y+2*b*y*w+c*w*w
    return F(c*r-2*b*s+a*t,a*c-b*b)


def parabola(k,t,x):
    # Choose the query h from a known nearest parameter x.
    h = (1-t*k)*x+k*k*x**3/2
    distance = (x-h)**2+(k*x*x/2-t)**2
    e = (distance-t*t)/(h*h)
    return (1-1/(1-e))/t


def check65(verbose=False):
    count = 0
    for n in range(4,16,2):
        points = [sum(1<<j for j in c) for c in combinations(range(1,n),n//2)]
        queries = [q for q in range(1,1<<n) if q.bit_count()%2==0]
        depth = adaptive(points,queries)
        if depth>len(list(depth_bound(len(points)))):
            raise AssertionError('depth')
        if verbose:
            print('n',n,'candidates',len(points),'greedy depth',depth)
        count += 1
    total = comb(100,50)//2
    bounds = list(depth_bound(total))
    if ((total-1).bit_length(),len(bounds))!=(96,97):
        raise AssertionError('100 slots')
    if verbose:
        print('n 100 counting lower 96 adaptive upper',len(bounds),'tail',bounds[-7:])
    count += 1
    loops = [(1,0,0,-1),(0,1,1,0),tuple(F(i,7) for i in [5,6,4,-5])]
    target = 2+F(4,287)
    for h in loops:
        if distortion(h,(16,1,18))!=target:
            raise AssertionError('attainment')
        count += 1
    for i,j in product(range(-32,33),repeat=2):
        det = 32**2-i*i-j*j
        if det<=0:
            continue
        vals = [distortion(h,(32+i,j,32-i)) for h in loops]
        predicted = [2+F(4*u*u,det) for u in (j,i,F(-32-5*i+5*j,7))]
        if vals!=predicted or max(vals)<target:
            raise AssertionError((i,j,vals,predicted))
        count += 1
    if verbose:
        print('metric grid and preceding cases',count)
    for a,b,c in product(range(-2,3),repeat=3):
        for t in (F(1,12),F(-1,12)):
            # Local graph of a quadratic. Verify the inverse Hessian formula.
            u,v,w = 1-t*a,-t*b,1-t*c
            d = u*w-v*v
            p,q,r = w/d,-v/d,u/d
            if (1-r/(p*r-q*q),q/(p*r-q*q),1-p/(p*r-q*q))!=(t*a,t*b,t*c):
                raise AssertionError('shape')
            count += 1
    for k,j in product(range(-4,5),(-2,-1,1,2)):
        t = F(j,16)
        estimates = [parabola(F(k),t,F(1,2**i)) for i in range(3,10)]
        errors = [abs(e-k) for e in estimates]
        if any(b>a for a,b in zip(errors,errors[1:])) or errors[-1]>F(1,1000):
            raise AssertionError((k,j,errors))
        if verbose and k==2 and j==2:
            print('true curvature 2, t=1/8, estimates',list(map(float,estimates)))
        count += 1
    return dict(id='NUM-LOOPS-065',kind='research',status='passed',cases_checked=count,
                description='Adaptive depths, optimal loop stretch and curvature inversion')


if __name__ == '__main__':
    print(check65(True))
