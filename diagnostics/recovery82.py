"""Learn partition scores from first splits. Exact arithmetic, standard library."""
from fractions import Fraction as F
from itertools import combinations
from random import Random


def canonical(n,weights):
    degree = [0]*n
    for (i,j),w in weights.items():
        degree[i] += w
        degree[j] += w
    total = sum(weights.values())*F(1,n-1)
    a = [(d-total)/(n-2) for d in degree]
    return {e:w-a[e[0]]-a[e[1]] for e,w in weights.items()}


def design(n):
    edges = [e for e in combinations(range(n-1),2) if e!=(0,1)]
    cells = list(combinations(range(1,n),n//2-1))
    Random(82).shuffle(cells)
    basis = {}
    for c in cells:
        half = frozenset((0,)+c)
        raw = [1]+[int((i in half)==(j in half)) for i,j in edges]
        row = list(map(F,raw))
        ops = []
        for p,v in basis.items():
            if row[p]:
                ops.append((p,row[p]))
                row = [x-row[p]*y for x,y in zip(row,v)]
        p = next((i for i,x in enumerate(row) if x),None)
        if p is None:
            continue
        scale = row[p]
        basis[p] = [x/scale for x in row]
        yield half,p,ops,scale,basis[p]
        if len(basis)==len(row):
            return
    raise AssertionError('rank')


def learn(n,plan,observe):
    """observe returns a rational Fisher trace for one specified bisection."""
    rhs = {}
    for half,p,ops,scale,_ in plan:
        v = F(observe(half))
        for i,k in ops:
            v -= k*rhs[i]
        rhs[p] = v/scale
    coeff = [0]*len(plan)
    for _,p,_,_,row in reversed(plan):
        coeff[p] = rhs[p]-sum(x*y for x,y in zip(row,coeff))
    w = dict.fromkeys(combinations(range(n),2),0)
    factor = F(n*n,4)
    for e,x in zip((e for e in w if n-1 not in e and e!=(0,1)),coeff[1:]):
        w[e] = factor*x
    mean = coeff[0]+sum(coeff[1:])*F(n//2-1,n-1)
    return mean*(n-1),canonical(n,w)


def contribution(model,cell):
    """Average this value over equal cells to predict the partition trace."""
    full,r = model
    n = 1+max(j for i,j in r)
    k = len(cell)
    return full*F(n-k,k*(n-1))+F(2,k*k)*sum(r[e] for e in combinations(sorted(cell),2))


def optima(model,n=16):
    """Deadline subsets numbered by bits 0,1,2. Store sums over states."""
    return schedule(lambda c:contribution(model,c),n)


def schedule(score,n=16):
    if n!=16:
        raise ValueError('three intermediate deadlines require 16 states')
    from math import lcm
    vals = {c:score(c) for size in (2,4,8) for c in combinations(range(n),size)}
    scale = lcm(*(x.denominator for x in vals.values()))
    dp = {(i,):(0,) for i in range(n)}
    for size in (2,4,8,16):
        nxt = {}
        for c in combinations(range(n),size):
            best = None
            for t in combinations(c[1:],size//2-1):
                a = (c[0],)+t
                b = tuple(i for i in c if i not in a)
                z = [x+y for x,y in zip(dp[a],dp[b])]
                best = z if best is None else list(map(max,best,z))
            if size<n:
                v = int(vals[c]*scale)*size
                best = [y for x in best for y in (x,x+v)]
            nxt[c] = best
        dp = nxt
    return tuple(F(x,n*scale) for x in dp[tuple(range(n))])


if __name__ == '__main__':
    for n in (4,8,16):
        print(n,len(list(design(n))))
