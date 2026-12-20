"""Exact small checks for round 47, standard library only."""
from fractions import Fraction as Q
from itertools import product


def need(x):
    if not x:
        raise AssertionError("round 47 discrepancy")


def rank(rows):
    basis = {}
    for row in rows:
        v = list(row)
        for i,b in basis.items():
            if v[i]:
                v = [x-v[i]*y for x,y in zip(v,b)]
        if any(v):
            j = next(i for i,x in enumerate(v) if x)
            basis[j] = [Q(x,v[j]) for x in v]
    return len(basis)


def profile(values,k,n):
    def cut(j):
        c = k**(n-j)
        return rank([values[i:i+c] for i in range(0,len(values),c)])
    return [cut(j) for j in range(n+1)]


def test(k,n,widths,expected,arcs):
    # Work in layer coordinates, then change to positive stochastic matrices.
    d = sum(widths)
    s = [[1]+[int(i<j)-j*int(i==j) for j in range(1,d)] for i in range(d)]
    inv = [[Q(x,d if j==0 else j*(j+1)) for x in row]
           for j,row in enumerate(zip(*s))]
    D = 100*k*d*d
    M = []
    for a in range(k):
        # Integer symbol coefficients. Negative label means constant 1.
        c = [[0]*d for _ in range(d)]
        for i,j,b in arcs:
            c[i][j] += 1 if b<0 else int(a==b)-int(a==k-1)
        m = [[Q(1,k*d)+sum(s[i][x]*c[x][y]*inv[y][j] for x in range(d)
                 for y in range(d))/D for j in range(d)] for i in range(d)]
        need(min(map(min,m))>0)
        M.append(m)
    T = [[sum(m[i][j] for m in M) for j in range(d)] for i in range(d)]
    need(all(sum(row)==1 for row in T+list(zip(*T))))
    paths = {():(Q(1,d),)*d}
    for l in range(1,n+1):
        paths = {w+(a,):tuple(sum(x*y for x,y in zip(v,col)) for col in zip(*m))
                 for w,v in paths.items() for a,m in enumerate(M)}
        gap = {w:(sum(v)-sum(paths[w[::-1]]))*D**l for w,v in paths.items()}
        if l<n:
            need(not any(gap.values()))
    need(all(gap[w]==expected(w)-expected(w[::-1]) for w in paths))
    r = profile(list(gap.values()),k,n)
    need(r==widths+widths[::-1] if n%2 else
         r==widths[:-1]+[2*widths[-1]]+widths[-2::-1])
    need(sum(r)==2*d)


def check47():
    def q(w,k):
        return lambda i,j: int(w[i]==j)-int(w[i]==k-1)
    # Two independent alternating planes.
    test(5,2,[1,2],lambda w:sum(q(w,5)(0,i)*q(w,5)(1,i+1) for i in (0,2)),
         [(0,1,0),(1,0,1),(0,2,2),(2,0,3)])
    # Odd central dimension with two different skew slices.
    def odd(w):
        a = q(w,4)
        return a(0,0)*a(1,0)*a(2,1)+a(0,1)*a(1,1)*a(2,2)
    stem = [(i,j,b) for b in range(3) for i,j in [(0,b+1),(b+1,0)]]
    test(4,3,[1,3],odd,stem+[(1,2,0),(2,3,1)])
    for h in (1,2,3):
        stem = [(i,j,0) for t in range(h) for i,j in [(t,t+1),(t+1,t)]]
        def even(w):
            a = q(w,2)
            v = 1
            for i in range(len(w)):
                if i!=h+1:
                    v *= a(i,0)
            return v
        test(2,2*h+2,[1]*(h+2),even,stem+[(h,h+1,0),(h+1,h,-1)])
        test(2,2*h+3,[1]*(h+1)+[2],
             lambda w:binary_odd(w,h),
             stem+[(h,h+1,0),(h+1,h,0),(h,h+2,-1),(h+2,h,-1),(h+1,h+2,0)])
    # Two signed output functions sharing a prefix, each supported at length two.
    rows = [[int(w==(0,b)) for b in range(2)] for w in product(range(2),repeat=2)]
    ranks = [rank([sum(rows,[])]),rank([sum(rows[:2],[]),sum(rows[2:],[])]),rank(rows)]
    need(ranks==[1,1,2])
    # All ternary labellings of four directed edges at rational flow points.
    cases = 9
    for m in (6,11):
        for j in range(1,m//2+1):
            for i in range(m-2*j+1):
                a,b,c = Q(i,m),Q(j,m),Q(m-2*j-i,m)
                flow = [[a,b],[b,c]]
                bound = max(a*b/(a+b),b*c/(b+c))
                best = 0
                for rule in product(range(3),repeat=4):
                    gap = 0
                    for x,y,z in product(range(2),repeat=3):
                        pair = (rule[2*x+y],rule[2*y+z])
                        gap += (int(pair==(0,1))-int(pair==(1,0)))*flow[x][y]*flow[y][z]/sum(flow[y])
                    best = max(best,abs(gap))
                need(best==bound and (3-best)**2>=8)
                cases += 1
    return dict(id='NUM-FOLD-047',kind='research',status='passed',cases_checked=cases,
                description='Positive folded realizations and joint contrast ranks')


def binary_odd(w,h):
    v = 1
    for i,b in enumerate(w):
        if i!=h+2:
            v *= 1-2*b
    return v


if __name__ == '__main__':
    print(check47())
