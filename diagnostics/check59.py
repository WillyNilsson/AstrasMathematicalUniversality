"""Round 59. Exact integer calculations, standard library only."""
from collections import Counter
from itertools import product, permutations, combinations
from math import comb, prod, isqrt
from fractions import Fraction


def mul(p, q):
    out = Counter()
    for a,x in p.items():
        for b,y in q.items():
            out[tuple(sorted(a+b))] += x*y
    return out


def residual(m, n):
    # Symbolic expansion of the V58 trace discrepancy.
    g = [[Counter(tuple(sorted((i*n+t,j*n+t))) for t in range(n))
          for j in range(m)] for i in range(m)]
    p = Counter()
    for i in range(m):
        p.update(g[i][i])
    out = mul(mul(p,p),p)
    for i,j in product(range(m), repeat=2):
        pair = mul(g[i][j],g[j][i])
        for a,x in mul(p,pair).items():
            out[a] -= 3*x
        for k in range(m):
            for a,x in mul(mul(g[i][j],g[j][k]),g[k][i]).items():
                out[a] += 2*x
    if any(v%6 for v in out.values()):
        raise ArithmeticError()
    return {a:v//6 for a,v in out.items() if v}


def gram_test(k,n):
    # Independent transfer input, Leibniz expansion on the Gram matrix.
    out = Counter()
    for perm in permutations(range(k)):
        term = {():sign(perm)}
        for i,j in enumerate(perm):
            term = mul(term,Counter(tuple(sorted((i*n+t,j*n+t))) for t in range(n)))
        out.update(term)
    return {a:v for a,v in out.items() if v}


def squares(poly):
    # Input variables are anonymous integers. No matrix shape supplied.
    nodes = {a[::2] for a,v in poly.items() if v>0 and a[::2]==a[1::2]}
    roots = []
    check = Counter()
    while nodes:
        u = min(nodes)
        nodes.remove(u)
        c = isqrt(poly[tuple(sorted(u+u))])
        root = {u:c}
        todo = [u]
        while todo:
            v = todo.pop()
            for w in sorted(nodes):
                a = poly.get(tuple(sorted(v+w)),0)
                if a and a*a == 4*poly[tuple(sorted(v+v))]*poly[tuple(sorted(w+w))]:
                    nodes.remove(w)
                    root[w] = Fraction(a,2*root[v])
                    todo.append(w)
        check.update(mul(root,root))
        roots.append(root)
    if {a:b for a,b in check.items() if b} != poly:
        raise ValueError('inconclusive square search')
    return roots


def infer(roots,m,n):
    supports = set()
    for root in roots:
        rows,cols = zip(*(divmod(x,n) for a in root for x in a))
        r,c = sorted(set(rows)),sorted(set(cols))
        k = len(r)
        if len(c)!=k or any(len(a)!=k for a in root):
            return None
        # Identify alternating multilinear forms directly via swaps.
        for a in root:
            if sorted(x//n for x in a)!=r or sorted(x%n for x in a)!=c:
                return None
        for i,j in combinations(r,2):
            for a,v in root.items():
                b = tuple(sorted((j if x//n==i else i if x//n==j else x//n)*n+x%n
                                 for x in a))
                if root.get(b,0)!=-v:
                    return None
        supports.add((tuple(r),tuple(c)))
    if roots and supports==set(product(combinations(range(m),k),combinations(range(n),k))):
        return k-1


def blocks(f):
    # Signed swaps on a sparse tensor, including implicit zero entries.
    left = set(range(len(next(iter(f)))))
    groups = []
    while left:
        i = min(left)
        group = [i]
        left.remove(i)
        for j in sorted(left):
            if all(f.get(a[:i]+(a[j],)+a[i+1:j]+(a[i],)+a[j+1:],0)==-v
                   for a,v in f.items()):
                group.append(j)
                left.remove(j)
        groups.append(group)
    return groups


def profile(groups):
    return [prod(comb(len(g),sum(i<t for i in g)) for g in groups)
            for t in range(sum(map(len,groups))+1)]


def sign(p):
    return (-1)**sum(x>y for i,x in enumerate(p) for y in p[i+1:])


def check59(verbose=False):
    count = 0
    for m,n in [(3,3),(3,4),(4,4),(4,5)]:
        poly = residual(m,n)
        roots = squares(poly)
        answer = infer(roots,m,n)
        if answer!=2 or len(roots)!=comb(m,3)*comb(n,3):
            raise AssertionError((m,n))
        if verbose:
            print('shape',m,n,'terms',len(poly),'squares',len(roots),'rank ceiling',answer)
        count += 1
        if m==n==3:
            permanent = {a:1 for a in roots[0]}
            if infer(squares(dict(mul(permanent,permanent))),m,n) is not None:
                raise AssertionError('false recognition')
            count += 1
    for k,n in [(2,5),(4,5)]:
        roots = squares(gram_test(k,n))
        answer = infer(roots,k,n)
        if answer!=k-1:
            raise AssertionError((k,n))
        if verbose:
            print('transfer',k,n,'squares',len(roots),'rank ceiling',answer)
        count += 1
    for d in (2,3,4):
        for g in combinations(range(2*d),d):
            other = sorted(set(range(2*d))-set(g))
            f = {tuple(x for _,x in sorted(zip(list(g)+other,a+b))):sign(a)*sign(b)
                 for a,b in product(permutations(range(d)),repeat=2)}
            found = profile(blocks(f))
            expected = profile([g,other])
            if found!=expected:
                raise AssertionError(g)
            count += 1
        if verbose:
            print('dimension',d,'grouped',profile([range(d),range(d,2*d)]),
                  'interleaved',profile([range(0,2*d,2),range(1,2*d,2)]))
    for a,b,c,d in product(range(7),repeat=4):
        tail = sum(sorted([a,b,c,d])[:2])
        total = a+b+c+d
        e = sum(prod(t) for t in combinations((a,b,c,d),3))
        if not total*tail**2<=6*e<=3*tail*total**2:
            raise AssertionError((a,b,c,d))
        count += 1
    for m in range(8,17):
        for t in range(2*m-16,m+1):
            weights = ((t,m-t),(m-t,16-2*m+t))
            choices = list(product(range(2),repeat=2))
            opt = max(sum(weights[i][j] for x,i,j in product(range(2),repeat=3)
                          if u[x^i]==v[x^j]==x) for u,v in product(choices,repeat=2))
            if opt!=max(16,2*t):
                raise AssertionError((m,t,opt))
            count += 1
    return dict(id='NUM-RESIDUAL-059',kind='research',status='passed',cases_checked=count,
                description='Square reconstruction, signed swaps, tail bounds and shared hints')


if __name__ == '__main__':
    print(check59(True))
