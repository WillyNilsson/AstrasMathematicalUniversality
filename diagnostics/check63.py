"""Round 63. Exact rational checks, standard library only."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod
from random import Random
if __package__:
    from .check59 import residual, mul
    from .check61 import generators, kernel, rank
    from .check62 import mm, dot
else:
    from check59 import residual, mul
    from check61 import generators, kernel, rank
    from check62 import mm, dot


def second(m,n):
    p = Counter()
    for i,j in combinations(range(m),2):
        for a,b in combinations(range(n),2):
            q = {(i*n+a,j*n+b):1,(i*n+b,j*n+a):-1}
            p.update(mul(q,q))
    return dict(p)


def metric(g,n):
    pairs = [(i,j) for i in range(n) for j in range(i,n)]
    index = {x:i for i,x in enumerate(pairs)}
    def equations():
        for op in g:
            for i,j in pairs:
                row = Counter()
                for u,v in ((i,j),(j,i)):
                    for k in range(n):
                        row[index[min(k,v),max(k,v)]] += op.get(k*n+u,0)
                yield row
    return [[v.get(j,0) for j in range(len(pairs))] for v in kernel(equations(),len(pairs))]


def transport(g,n):
    # Hidden coordinates y = H D x with a reflection and unequal stretches.
    h = [[int(i==j)-(F(2,min(3,n-3*(i//3))) if i//3==j//3 else 0) for j in range(n)] for i in range(n)]
    s = [[h[i][j]*(j+1) for j in range(n)] for i in range(n)]
    inv = [[F(h[i][j],i+1) for j in range(n)] for i in range(n)]
    mixed = []
    for a in g:
        mat = [[a.get(i*n+j,0) for j in range(n)] for i in range(n)]
        b = mm(mm(s,mat),inv)
        mixed.append({i*n+j:b[i][j] for i,j in product(range(n),repeat=2) if b[i][j]})
    truth = mm(list(zip(*inv)),inv)
    return mixed,[truth[i][j] for i in range(n) for j in range(i,n)]


def cp_order(terms):
    # Group identical local factor lists. Coefficients absorbed into the factors.
    groups = {}
    for i,local in enumerate(zip(*terms)):
        groups.setdefault(local,[]).append(i)
    dims = tuple(map(len,groups.values()))
    grams = [[[dot(x,y) for y in local] for x in local] for local in groups]
    R = len(terms)
    def gram(t):
        return [[prod(g[i][j]**a for g,a in zip(grams,t)) for j in range(R)] for i in range(R)]
    dp = {}
    for state in product(*(range(d+1) for d in dims)):
        other = tuple(d-t for d,t in zip(dims,state))
        cost = rank(mm(gram(state),gram(other)))
        best,seq = min(((dp[prev][0],dp[prev][1]+(list(groups.values())[i][t-1],))
                        for i,t in enumerate(state) if t
                        for prev in [state[:i]+(t-1,)+state[i+1:]]),default=(0,()))
        dp[state] = cost+best,seq
    return len(dp),dp[dims]


def elementary(x,k):
    return sum(prod(t) for t in combinations(x,k))


def consensus(reports):
    totals = Counter()
    weights = Counter()
    for patch in reports:
        weights.update(patch.keys())
        totals.update(patch)
    means = {k:F(v,weights[k]) for k,v in totals.items()}
    scatter = sum((x-means[k])**2 for row in reports for k,x in row.items())
    return means,weights,scatter


def sample_check(rng):
    # A full 2 by 2 observation, a row, a column and the shared corner.
    # Counts [[4,2],[2,1]] factor as (2,1) outer (2,1).
    patches = [[0,1,2,3],[0,1],[0,2],[0]]
    reports = [{k:rng.randrange(-6,7) for k in patch} for patch in patches]
    y,w,s = consensus(reports)
    u,v = [rng.randrange(-3,4) for _ in range(2)],[rng.randrange(-3,4) for _ in range(2)]
    x = [a*b for a in u for b in v]
    direct = sum((z-x[k])**2 for row in reports for k,z in row.items())
    if direct!=s+sum(w[k]*(x[k]-y[k])**2 for k in y):
        raise AssertionError('weighted decomposition')
    # Eigenvalues of the whitened Gram matrix sum to t with product d.
    # The rank-one squared error is its smaller eigenvalue. Check the
    # candidate excess cost against that root without floating point.
    t = sum(w[k]*y[k]**2 for k in y)
    d = 4*(y[0]*y[3]-y[1]*y[2])**2
    excess = direct-s
    if 2*excess<t and excess**2-t*excess+d>0:
        raise AssertionError('candidate undercuts optimum')


def check63(verbose=False):
    rng = Random(63)
    count = 0
    for m,n,k,dim in [(3,3,3,0),(3,4,3,0),(4,4,3,1),(3,3,2,1),(3,4,2,1)]:
        size = m*n
        g = generators([(residual if k==3 else second)(m,n)],size,False)
        mixed,truth = transport(g,size)
        solutions = metric(mixed,size)
        if len(solutions)!=dim or (dim and rank(solutions+[truth])!=1):
            raise AssertionError((m,n,k,len(solutions)))
        count += 1
        if verbose:
            print('shape',m,n,'minor order',k,'generators',len(g),'metric dimension',len(solutions))
    for length in (4,20,50):
        slots = [0,1]*length
        rng.shuffle(slots)
        vec = ((1,1),(1,-1))
        terms = [[vec[bits[i]] for i in slots] for bits in product(range(2),repeat=2)]
        states,(cost,seq) = cp_order(terms)
        if states!=(length+1)**2 or cost!=4*length-1 or sorted(seq)!=list(range(2*length)):
            raise AssertionError('compressed order')
        count += 1
        if verbose:
            print('slots',2*length,'states',states,'cost',cost)
    for x in product(range(5),repeat=5):
        y = sorted(x,reverse=True)
        for r in range(1,5):
            if not y[r-1]:
                continue
            t = sum(y[r:])
            q = F(elementary(y,r+1),elementary(y,r))
            if not (q<=t<=(r+1)*q and t-q<=t*t*sum(F(1,a) for a in y[:r])):
                raise AssertionError('tail')
            count += 1
    for _ in range(256):
        sample_check(rng)
        count += 1
    # Independent finite optimization on integer rank-one candidates.
    patches = [{0:2,1:0,2:0,3:1},{0:0,1:0},{0:1,2:0},{0:1}]
    y,w,scatter = consensus(patches)
    best = min(sum((x[k]-v)**2 for row in patches for k,v in row.items())
               for x in product(range(-2,3),repeat=4) if x[0]*x[3]==x[1]*x[2])
    if scatter!=2 or best!=3 or y!={0:1,1:0,2:0,3:1}:
        raise AssertionError('heterogeneous example')
    count += 1
    if verbose:
        print('patch scatter',scatter,'best integer cost',best)
    return dict(id='NUM-METRIC-063',kind='research',status='passed',cases_checked=count,
                description='Invariant metrics, compressed ordering, patches and tail bounds')


if __name__ == '__main__':
    print(check63(True))
