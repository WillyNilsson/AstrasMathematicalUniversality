"""Round 62. Standard library, exact rational checks."""
from fractions import Fraction as F
from itertools import combinations, product, permutations
from collections import Counter
from math import comb, prod
from random import Random
if __package__:
    from .check59 import blocks, residual, squares, sign
    from .check61 import generators, kernel, rank
else:
    from check59 import blocks, residual, squares, sign
    from check61 import generators, kernel, rank


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def mm(a,b):
    cols = list(zip(*b))
    return [[dot(row,col) for col in cols] for row in a]


def moments(a,k):
    b = a
    ans = []
    for _ in range(k):
        ans.append(sum(row[i] for i,row in enumerate(b)))
        b = mm(a,b)
    return ans


def shape(n,g):
    (pair,) = [(i,n//i) for i in range(1,n+1)
               if n%i==0 and i<=n//i and i*i+(n//i)**2-1==len(g)]
    return pair


def lines(n,g):
    nb = [set([i]) for i in range(n)]
    for a in g:
        for index in a:
            i,j = divmod(index,n)
            nb[i].add(j)
            nb[j].add(i)
    return {frozenset(nb[i]&nb[j]) for i in range(n) for j in nb[i] if j!=i}


def dense(g,n):
    # Conjugate by the rational orthogonal reflection I-2*11^T/N.
    out = []
    for op in g:
        a = [[op.get(i*n+j,0) for j in range(n)] for i in range(n)]
        row = list(map(sum,a))
        col = list(map(sum,zip(*a)))
        out.append([a[i][j]-F(2,n)*(row[i]+col[j])+F(4,n*n)*sum(row)
                    for i,j in product(range(n),repeat=2)])
    return out


def orthogonal(g):
    basis = []
    for a in g:
        for b,w in basis:
            c = dot(a,b)/w
            if c:
                a = [u-c*v for u,v in zip(a,b)]
        basis.append((a,dot(a,a)))
    return basis


def recover(basis,x):
    n = len(x)
    a,b = shape(n,basis)
    images = [([dot(u[i:i+n],x) for i in range(0,n*n,n)],w) for u,w in basis]
    d = rank([y for y,_ in images])
    (r,) = [t for t in range(a+1) if t*(a+b-t)==d]
    matrix = [[F(x[i]*x[j],n)+sum(y[i]*y[j]/w for y,w in images)
               for j in range(n)] for i in range(n)]
    p = [None]
    for k,t in enumerate(moments(matrix,a),1):
        cross = sum(F(comb(k,j),b**j*a**(k-j))*p[j]*p[k-j] for j in range(1,k))
        p.append((t-cross)/(F(a,b**k)+F(b,a**k)))
    return r,p[1:]


def boundary(faces,lower):
    index = {x:i for i,x in enumerate(lower)}
    rows = []
    for f in faces:
        row = [0]*len(lower)
        for i in range(len(f)):
            row[index[f[:i]+f[i+1:]]] = (-1)**i
        rows.append(row)
    return rows


def complex_test(faces,top,k):
    low = sorted({s for f in faces for s in combinations(f,k)})
    c = boundary(top,faces)
    b = list(zip(*boundary(faces,low))) if faces else []
    cycles = list(kernel([dict(enumerate(t)) for t in b],len(faces)))
    h = len(cycles)-rank(c)
    # Merge top faces along shared facets, test completeness of components.
    groups = [{t} for t in top]
    for s,t in combinations(top,2):
        if len(set(s)&set(t))==k+1:
            a = next(g for g in groups if s in g)
            b0 = next(g for g in groups if t in g)
            if a!=b0:
                groups.remove(b0)
                a.update(b0)
    full = all(comb(len(set().union(*g)),k+2)==len(g) for g in groups)
    eq = []
    for v in cycles:
        z = [sum(t[i]*u for i,u in v.items()) for t in c]
        for j in range(len(faces)):
            eq.append(dict(enumerate([u*t[j] for u,t in zip(z,c)]+[-v.get(j,0)])))
    target = len(top)
    ws = [s for s in kernel(eq,target+1) if target in s]
    ok = any(all(s.get(i,0)*s[target]>0 for i in range(target)) for s in ws)
    if ok!=(h==0 and full):
        raise AssertionError((faces,top,h,ok))
    if ok:
        for g in groups:
            size = len(set().union(*g))
            if any(ws[0][top.index(t)]*size!=ws[0][target] for t in g):
                raise AssertionError('weight')
    return 'hidden' if h else 'exact' if ok else 'distorted'


def orbit_dp(tensor):
    groups = blocks(tensor)
    dims = tuple(map(len,groups))
    best = {}
    for state in product(*(range(d+1) for d in dims)):
        take = {i for g,t in zip(groups,state) for i in g[:t]}
        mat = {(tuple(x[i] for i in sorted(take)),
                tuple(x[i] for i in range(len(x)) if i not in take)):v for x,v in tensor.items()}
        rows,cols = map(set,zip(*mat))
        cost = rank([[mat.get((i,j),0) for j in cols] for i in rows])
        best[state] = cost+min((best[state[:i]+(t-1,)+state[i+1:]]
                              for i,t in enumerate(state) if t),default=0)
    return len(best),best[dims]


def check62(verbose=False):
    rng = Random(62)
    count = 0
    for m,n in [(3,3),(3,4),(4,4)]:
        N = m*n
        order = list(range(N))
        rng.shuffle(order)
        p = {tuple(sorted(order[i] for i in a)):v for a,v in residual(m,n).items()}
        g = generators(squares(p),N,True)
        rows = [order[i*n:(i+1)*n] for i in range(m)]
        if lines(N,g)!={frozenset(a) for a in rows+list(zip(*rows))}:
            raise AssertionError('layout')
        count += 1
        basis = orthogonal(dense(g,N))
        for t in range(m+1):
            for _ in range(2):
                a = [[rng.randrange(-3,4) for j in range(n)] if i<t else [0]*n
                     for i in range(m)]
                x = [0]*N
                for j,v in zip(order,sum(a,[])):
                    x[j] = v
                z = [v-F(2*sum(x),N) for v in x]
                if recover(basis,z)!=(rank(a),moments(mm(a,list(zip(*a))),m)):
                    raise AssertionError((recover(basis,z),rank(a),moments(mm(a,list(zip(*a))),m)))
                count += 1
        # Rank remains readable with non-orthogonal mixing.
        scale = [i+1 for i in range(N)]
        for t in range(m+1):
            x = [0]*N
            for i in range(t):
                x[order[i*n+i]] = 1
            mixed = [s*(v-F(2*sum(x),N)) for s,v in zip(scale,x)]
            imgs = [[sum(F(scale[i],scale[j])*u[i*N+j]*mixed[j] for j in range(N))
                     for i in range(N)] for u,w in basis]
            if rank(imgs)!=t*(m+n-t):
                raise AssertionError('nonorthogonal')
            count += 1
        if verbose:
            print('shape' ,m,n,'directions',len(g),'mixed tests',2*(m+1))
    # Same observed vector and Lie algebra, different physical metric.
    # X=I versus X=diag(2,1,1) followed by inverse left scaling.
    # The group normalizes the action. Squared singular sums differ.
    for k,n in [(2,5),(3,6)]:
        stats = Counter()
        base = list(combinations(range(n),k+1))
        for mask in (product((0,1),repeat=len(base)) if k==2 else [(1,)*len(base)]):
            faces = [f for f,b in zip(base,mask) if b]
            choices = [t for t in combinations(range(n),k+2)
                       if all(s in faces for s in combinations(t,k+1))]
            for bits in product((0,1),repeat=len(choices)):
                top = [t for t,b in zip(choices,bits) if b]
                stats[complex_test(faces,top,k)] += 1
                count += 1
        if verbose:
            print('dimension',k,stats)
    for sizes in [(2,2,2),(3,3),(4,3),(4,4)]:
        order = list(range(sum(sizes)))
        rng.shuffle(order)
        tensor = {tuple(sum(w,())[i] for i in order):prod(sign(a) for a in w)
                  for w in product(*(permutations(range(m)) for m in sizes))}
        states,cost = orbit_dp(tensor)
        if states!=prod(m+1 for m in sizes) or cost!=1+sum(2**m-1 for m in sizes):
            raise AssertionError('order')
        if verbose:
            print('factors',sizes,'full',2**sum(sizes),'states',states,'cost',cost)
        count += 1
    return dict(id='NUM-REVERSE-062',kind='research',status='passed',cases_checked=count,
                description='Layout and moments, higher simplicial calibration and subset orbits')


if __name__ == '__main__':
    print(check62(True))
