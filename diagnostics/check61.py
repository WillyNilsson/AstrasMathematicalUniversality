"""Round 61, exact rational checks and finite searches. Standard library."""
from collections import defaultdict, Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import prod
from random import Random
if __package__:
    from .check59 import residual, squares, sign
else:
    from check59 import residual, squares, sign


def kernel(rows, width):
    pivots = {}
    for row in rows:
        a = {x:F(v) for x,v in row.items() if v}
        while a:
            i = min(a)
            if i not in pivots:
                pivots[i] = {j:v/a[i] for j,v in a.items()}
                break
            c = a[i]
            for j,v in pivots[i].items():
                a[j] = a.get(j,0)-c*v
                if not a[j]:
                    del a[j]
    for j in range(width):
        if j in pivots:
            continue
        v = {j:1}
        for i in sorted(pivots,reverse=True):
            s = -sum(b*v.get(k,0) for k,b in pivots[i].items())
            if s:
                v[i] = s
        yield v


def generators(polys,n,span):
    # All n^2 coordinate changes, with an optional unknown action on the roots.
    width = n*n+(len(polys)**2 if span else 0)
    def equations():
        for h,p in enumerate(polys):
            eq = defaultdict(Counter)
            for a,c in p.items():
                for j,u in enumerate(a):
                    for v in range(n):
                        b = tuple(sorted(a[:j]+a[j+1:]+(v,)))
                        eq[b][n*u+v] += c
            if span:
                for l,q in enumerate(polys):
                    for a,c in q.items():
                        eq[a][n*n+h*len(polys)+l] -= c
            yield from eq.values()
    return [{i:v for i,v in row.items() if i<n*n} for row in kernel(equations(),width)]


def rank(rows):
    basis = {}
    for row in rows:
        a = list(row)
        for i,b in basis.items():
            if a[i]:
                t = a[i]
                a = [u-t*v for u,v in zip(a,b)]
        if any(a):
            k = next(i for i,v in enumerate(a) if v)
            basis[k] = [F(v,a[k]) for v in a]
    return len(basis)


def graph(n,edges):
    index = {e:i for i,e in enumerate(edges)}
    m = len(edges)
    triangles = []
    for i,j,k in combinations(range(n),3):
        if all(e in index for e in [(i,j),(i,k),(j,k)]):
            row = [0]*m
            row[index[i,j]],row[index[i,k]],row[index[j,k]] = 1,-1,1
            triangles.append(row)
    incidence = [[int(v==a)-int(v==b) for a,b in edges] for v in range(n)]
    d = m-rank(incidence)
    holes = d-rank(triangles)
    lap = [[sum(r[i]*r[j] for r in triangles) for i in range(m)] for j in range(m)]
    # Independent exact check on all cycle directions (nullspace of incidence).
    scalar = None
    exact = True
    for v in kernel([dict(enumerate(r)) for r in incidence],m):
        y = [sum(a[j]*c for j,c in v.items()) for a in lap]
        if scalar is None:
            i = next(iter(v))
            scalar = F(y[i],v[i])
        if scalar<=0 or any(y[i]!=scalar*v.get(i,0) for i in range(m)):
            exact = False
            break
    # Maximal cliques, including bridges, in the nontrivial components.
    cliques = []
    for k in range(n,1,-1):
        for s in combinations(range(n),k):
            if all(e in index for e in combinations(s,2)) and not any(set(s)<=c for c in cliques):
                cliques.append(set(s))
    # Acyclicity of the vertex-clique incidence graph by union-find.
    parent = list(range(n+len(cliques)))
    def find(i):
        while parent[i]!=i:
            i = parent[i]
        return i
    forest = True
    for j,c in enumerate(cliques,n):
        for v in c:
            a,b = find(v),find(j)
            if a==b:
                forest = False
            parent[a] = b
    sizes = {len(c) for c in cliques if len(c)>2}
    if exact!=(forest and len(sizes)<=1) or (exact and d and sizes!={scalar}):
        raise AssertionError((edges,holes,scalar,sizes))
    # Solve L v = v for weights on a cycle basis. A pair of incident edges
    # determines its triangle weight uniquely, so any solution is unique.
    equations = []
    for v in kernel([dict(enumerate(r)) for r in incidence],m):
        y = [sum(t[j]*c for j,c in v.items()) for t in triangles]
        for i in range(m):
            equations.append(dict(enumerate([t[i]*b for t,b in zip(triangles,y)]+[-v.get(i,0)])))
    target = len(triangles)
    solutions = [s for s in kernel(equations,target+1) if target in s]
    positive = any(all(s.get(i,0)*s[target]>0 for i in range(target)) for s in solutions)
    if positive!=forest:
        raise AssertionError(('weights',edges))
    return d,holes,exact


def split(tensor):
    n = len(next(iter(tensor)))
    for k in range(1,n//2+1):
        for a in combinations(range(n),k):
            b = tuple(i for i in range(n) if i not in a)
            mat = {(tuple(x[i] for i in a),tuple(x[i] for i in b)):v for x,v in tensor.items()}
            (r,c),pivot = next(iter(mat.items()))
            u = {i:v for (i,j),v in mat.items() if j==c}
            w = {j:F(v,pivot) for (i,j),v in mat.items() if i==r}
            if len(u)*len(w)==len(mat) and all(mat.get((i,j))==x*y for i,x in u.items()
                                                for j,y in w.items()):
                return [tuple(side[i] for i in group) for side,t in ((a,u),(b,w))
                        for group in split(t)]
    return [tuple(range(n))]


def optimal(tensor):
    # Subset dynamic programming inside each discovered factor.
    n = len(next(iter(tensor)))
    dp = {0:(1,())}
    for mask in range(1,1<<n):
        mat = {(tuple(v for i,v in enumerate(x) if (mask>>i)&1),
                tuple(v for i,v in enumerate(x) if not (mask>>i)&1)):t
               for x,t in tensor.items()}
        rows,cols = map(set,zip(*mat))
        cost = rank([[mat.get((i,j),0) for j in cols] for i in rows])
        dp[mask] = min((dp[mask^(1<<i)][0]+cost,dp[mask^(1<<i)][1]+(i,))
                       for i in range(n) if (mask>>i)&1)
    return dp[(1<<n)-1]


def plan(tensor):
    cost,order = 1,()
    pivot = next(iter(tensor))
    for group in split(tensor):
        part = {tuple(x[i] for i in group):v for x,v in tensor.items()
                if all(x[j]==pivot[j] for j in range(len(x)) if j not in group)}
        local,indices = optimal(part)
        cost += local-1
        order += tuple(group[i] for i in indices)
    return cost,order


def check61(verbose=False):
    rng = Random(61)
    count = 0
    for m,n,expected in [(3,3,16),(3,4,14),(4,4,12)]:
        order = list(range(m*n))
        rng.shuffle(order)
        p = {tuple(sorted(order[i] for i in a)):v for a,v in residual(m,n).items()}
        strict = generators([p],m*n,False)
        broad = generators(squares(p),m*n,True)
        if verbose:
            print('shape',m,n,'strict',len(strict),'span',len(broad))
        if (len(strict),len(broad))!=(expected,m*m+n*n-1):
            raise AssertionError('generator dimensions')
        count += 1
    for n in range(3,6):
        all_edges = list(combinations(range(n),2))
        stats = Counter()
        for bits in product((0,1),repeat=len(all_edges)):
            d,h,exact = graph(n,[e for e,b in zip(all_edges,bits) if b])
            stats['acyclic' if not d else 'exact' if exact else 'hidden' if h else 'distorted'] += 1
            count += 1
        if verbose:
            print('graphs',n,stats)
    ring = [(i,(i+1)%4) for i in range(4)]
    ring += [(j,4+i) for i in range(4) for j in (i,(i+1)%4)]
    if graph(8,[tuple(sorted(e)) for e in ring])!=(5,1,False):
        raise AssertionError('ring')
    count += 1
    for sizes in [(2,2,2),(3,3,2),(4,3),(3,2,1)]:
        source = [tuple(permutations(range(m))) for m in sizes]
        for _ in range(12):
            idx = list(range(sum(sizes)))
            rng.shuffle(idx)
            tensor = {tuple(sum(w,())[i] for i in idx):prod(sign(a) for a in w)
                      for w in product(*source)}
            actual = {frozenset(g) for g in split(tensor)}
            cost,schedule = plan(tensor)
            if cost!=1+sum(2**m-1 for m in sizes) or sorted(schedule)!=list(range(sum(sizes))):
                raise AssertionError('order')
            expected = {frozenset(idx.index(i) for i in range(sum(sizes[:k]),sum(sizes[:k+1])))
                        for k in range(len(sizes))}
            if actual!=expected:
                raise AssertionError('factors')
            count += 1
    return dict(id='NUM-SYMMETRY-061',kind='research',status='passed',cases_checked=count,
                description='Infinitesimal generators, graph classification and factor recovery')


if __name__ == '__main__':
    print(check61(True))
