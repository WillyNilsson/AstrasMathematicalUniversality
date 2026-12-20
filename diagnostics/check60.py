"""Round 60. Exact finite searches, Python standard library."""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, prod
from fractions import Fraction as F
from random import Random
if __package__:
    from .check59 import residual, squares
else:
    from check59 import residual, squares


def preserves(roots, mapping):
    # The recovered roots here have disjoint monomial supports.
    for root in roots:
        d = Counter()
        for term,v in root.items():
            for j,x in enumerate(term):
                if x in mapping:
                    d[tuple(sorted(term[:j]+term[j+1:]+(mapping[x],)))] += v
        for basis in roots:
            p = next(iter(basis))
            if d[p]:
                factor = F(d[p],basis[p])
                for a,c in basis.items():
                    d[a] -= factor*c
        if any(d.values()):
            return False
    return True


def discover(poly, size):
    # Anonymous coordinates. Search for short sign symmetries.
    supports = []
    for width in range(1,size+1):
        supports += [s for s in combinations(range(size),width)
                    if not any(set(b)<=set(s) for b in supports)
                    if all(sum(x in s for x in term)%2==0 for term in poly)]
        if all(any(i in s and j not in s for s in supports) for i,j in permutations(range(size),2)):
            break
    # Infinitesimal test for simultaneous additions into disjoint supports.
    roots = squares(poly)
    moves = []
    strict = 0
    for a,b in permutations(supports,2):
        if set(a)&set(b):
            continue
        for p in permutations(b):
            if len(a)!=len(b):
                continue
            d = Counter()
            mapping = dict(zip(a,p))
            for term,v in poly.items():
                for j,x in enumerate(term):
                    if x in mapping:
                        d[tuple(sorted(term[:j]+term[j+1:]+(mapping[x],)))] += v
            if not any(d.values()):
                strict += 1
            if preserves(roots,mapping):
                moves.append(tuple(mapping.items()))
    return supports,moves,strict


def components(n,supports,moves):
    unseen = set(product((-1,0,1), repeat=n))
    out = []
    while unseen:
        seed = unseen.pop()
        stack = [seed]
        best = n
        total = 0
        while stack:
            a = stack.pop()
            best = min(best,sum(x!=0 for x in a))
            total += 1
            for s in supports:
                b = tuple(-x if i in s else x for i,x in enumerate(a))
                if b in unseen:
                    unseen.remove(b)
                    stack.append(b)
            for move in moves:
                for t in (1,-1):
                    b = list(a)
                    for i,j in move:
                        b[i] += t*a[j]
                    b = tuple(b)
                    if b in unseen:
                        unseen.remove(b)
                        stack.append(b)
        out.append((best,total,seed))
    return sorted(out)


def compress(x,moves):
    # Isolate a nonzero coordinate by clearing all reachable neighbours.
    a = list(x)
    protected = set()
    while True:
        p = next((i for i,v in enumerate(a) if v and i not in protected), None)
        if p is None:
            break
        protected.add(p)
        for move in moves:
            for i,j in move:
                if j==p and a[i]:
                    scale = F(a[i],a[p])
                    for u,v in move:
                        a[u] -= scale*a[v]
    return sum(bool(v) for v in a)


def reference(x,order,m,n):
    # Independent validation only. Undo the scrambling and eliminate by columns.
    rows = [[x[order[i*n+j]] for j in range(n)] for i in range(m)]
    rank = 0
    for j in range(n):
        pivot = next((r for r in rows if r[j]),None)
        if pivot is None:
            continue
        rows.remove(pivot)
        rank += 1
        rows = [[pivot[j]*a-r[j]*b for a,b in zip(r,pivot)] for r in rows]
    return rank


def value(poly,x):
    return sum(v*prod(x[i] for i in a) for a,v in poly.items())


def curl_energy(x):
    return sum((x[i,j]+x[j,k]-x[i,k])**2 for i,j,k in combinations([0]+[j for i,j in x if i==0],3))


def search_shifts(n):
    edges = list(combinations(range(n),2))
    for k in range(1,len(edges)+1):
        solutions = []
        for support in combinations(edges,k):
            for signs in product((-1,1),repeat=k-1):
                v = dict.fromkeys(edges,0)
                v.update(zip(support,(1,)+signs))
                if curl_energy(v)==0:
                    solutions.append(v)
        if solutions:
            return solutions


def graph_test(n,x):
    base = curl_energy(x)
    # Anchor all edges at vertex 0 via a change of potential.
    y = {(i,j):v+x.get((0,i),0)-x.get((0,j),0) for (i,j),v in x.items()}
    r = {}
    for e in x:
        if e[0]:
            z = x.copy()
            z[e] += 1
            r[e] = F(curl_energy(z)-base-(n-2),2*n)
    for i in range(1,n):
        r[0,i] = sum(v*((a==i)-(b==i)) for (a,b),v in r.items() if a)
    if n*sum(t*t for t in r.values())!=base:
        raise AssertionError('energy')
    for i,j in x:
        if i and r[i,j]+r[0,i]-r[0,j]!=y[i,j]:
            raise AssertionError('orientation')


def costs(sizes):
    def visit(done,total):
        here = prod(comb(m,j) for m,j in zip(sizes,done))
        if done==sizes:
            yield total+here
        for i,j in enumerate(done):
            if j<sizes[i]:
                yield from visit(done[:i]+(j+1,)+done[i+1:],total+here)
    yield from visit((0,)*len(sizes),0)


def check60(verbose=False):
    rng = Random(60)
    count = 0
    for m,n in [(3,3),(3,4),(4,4)]:
        order = list(range(m*n))
        rng.shuffle(order)
        poly = {tuple(sorted(order[i] for i in a)):v for a,v in residual(m,n).items()}
        supports,moves,strict = discover(poly,m*n)
        if verbose:
            print('strict',strict)
        if strict!={(3,3):12,(3,4):6,(4,4):0}[m,n]:
            raise AssertionError('strict moves')
        if (len(supports),len(moves))!=(m+n,m*(m-1)+n*(n-1)):
            raise AssertionError('symmetries')
        if m==n==3:
            parts = components(9,supports,moves)
            if len(parts)!=22:
                raise AssertionError('components')
            samples = product((-1,0,1),repeat=9)
        else:
            samples = [tuple(rng.randrange(-2,3) for _ in order) for _ in range(100)]
            for k in range(4):
                for _ in range(10):
                    u = [[rng.randrange(-2,3) for _ in range(k)] for _ in range(m)]
                    v = [[rng.randrange(-2,3) for _ in range(k)] for _ in range(n)]
                    x = [0]*len(order)
                    for a,b in product(range(m),range(n)):
                        x[order[a*n+b]] = sum(i*j for i,j in zip(u[a],v[b]))
                    samples.append(x)
        obs = Counter()
        for x in samples:
            size = compress(x,moves)
            if size!=reference(x,order,m,n):
                raise AssertionError('compression mismatch')
            obs[size,value(poly,x)==0] += 1
        if verbose:
            print(m,n,'supports',len(supports),'moves',len(moves),'observations',sorted(obs.items()))
        ceiling = max(s for s,z in obs if z)
        if verbose:
            print('inferred ceiling',ceiling)
        if ceiling!=2 or any((s<=ceiling)!=z for s,z in obs):
            raise AssertionError(obs)
        count += sum(obs.values())
    for n in range(3,7):
        shifts = search_shifts(n)
        if len(shifts)!=n or any(sum(bool(t) for t in s.values())!=n-1 for s in shifts):
            raise AssertionError('shifts')
        edges = list(combinations(range(n),2))
        tests = (product((-1,0,1),repeat=len(edges)) if n<=4 else
                 [tuple(rng.randrange(-4,5) for _ in edges) for _ in range(100)])
        for x in tests:
            graph_test(n,dict(zip(edges,x)))
            count += 1
        if verbose:
            print('graph',n,'shortest shifts',len(shifts),'extra probes',comb(n-1,2))
    for sizes in [(4,4),(3,3,3),(2,3,4),(1,2,3,3)]:
        vals = list(costs(sizes))
        if min(vals)!=1+sum(2**m-1 for m in sizes):
            raise AssertionError(sizes)
        if verbose:
            print(sizes,len(vals),min(vals),max(vals))
        count += len(vals)
    return dict(id='NUM-MOVES-060',kind='research',status='passed',cases_checked=count,
                description='Compression, graph residuals and schedule costs')


if __name__ == '__main__':
    print(check60(True))
