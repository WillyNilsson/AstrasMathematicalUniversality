"""Round 49 exact benchmark. Standard library only."""
from itertools import product
from collections import Counter
from fractions import Fraction


def need(x):
    if not x:
        raise AssertionError('round 49 mismatch')


def rank(rows):
    basis = {}
    for row in rows:
        v = list(row)
        for i,b in basis.items():
            if v[i]:
                v = [x-v[i]*y for x,y in zip(v,b)]
        if any(v):
            j = next(i for i,x in enumerate(v) if x)
            basis[j] = [Fraction(x,v[j]) for x in v]
    return len(basis)


def raw(d,n):
    # Count equally likely tapes and independent endpoint choices.
    C = Counter()
    for path in product(range(d),repeat=n+1):
        for coins in product(range(2),repeat=n):
            C[tuple(d*b+path[t+b] for t,b in enumerate(coins))] += 1
    need(sum(C.values())==d**(n+1)*2**n)
    return C


def compressed(d,q,f,n):
    # State is the current A label. Count pairs of A,B labels.
    c = Counter(zip(f[:d],f[d:]))
    h = Counter(f[:d])
    # Unnormalized prefix weights times h. Denominator d*(2*d)^n.
    paths = {():[h[x] for x in range(q)]}
    for _ in range(n):
        paths = {w+(z,):[v[z]*h[y]+sum(v)*c[y,z] for y in range(q)]
                 for w,v in paths.items() for z in range(q)}
    return {w:sum(v) for w,v in paths.items() if sum(v)}


def pairtest(d):
    k = 2*d
    C = raw(d,2)
    D = 4*d**3
    # Recover symmetrized matrix, scaled by 2D, solely via binary queries.
    def probe(S):
        return sum(C[i,j] for i in S for j in S)
    diag = [probe([i]) for i in range(k)]
    H = [[2*diag[i] if i==j else probe([i,j])-diag[i]-diag[j]
          for j in range(k)] for i in range(k)]
    G = [[C[i,j]-C[j,i] for j in range(k)] for i in range(k)]
    need(all(H[i][j]==C[i,j]+C[j,i] for i,j in product(range(k),repeat=2)))
    need(rank(H)==2*d-1 and rank(G)==2*d-2)
    need(rank([[C[i,j] for j in range(k)] for i in range(k)])==d)
    need(sum(abs(x) for row in G for x in row)*d==D*(d-1))
    # Binary tests on paired indices alone. Reconstruct the symmetric index law.
    groups = [{i,i+d} for i in range(d)]
    index = [[2*probe(a) if i==j else probe(a|b)-probe(a)-probe(b)
              for j,b in enumerate(groups)] for i,a in enumerate(groups)]
    need(rank(index)==d)
    need(all(index[i][j]==2*(3*d+d*d*int(i==j))
             for i,j in product(range(d),repeat=2)))
    # A+B contrasts identified even without measuring an ordered pair.
    for i in range(d-1):
        for sign in (-1,1):
            v = [int(j==i)-int(j==d-1) for j in range(d)]
            v += [sign*x for x in v]
            need([sum(a*b for a,b in zip(row,v)) for row in H]
                 ==[sign*d*d*x for x in v])


def check49(verbose=False):
    for d in range(2,13):
        pairtest(d)
    total = 11
    for d,q,n in ((3,2,5),(3,3,4),(4,2,4)):
        C = raw(d,n)
        P = raw(d,2)
        peak = 0
        nonzero = 0
        for f in product(range(q),repeat=2*d):
            observed = Counter()
            for w,x in C.items():
                observed[tuple(f[i] for i in w)] += x
            need(observed==compressed(d,q,f,n))
            J = [[0]*q for _ in range(q)]
            for (i,j),x in P.items():
                J[f[i]][f[j]] += x
            peak = max(peak,rank(J))
            if q==3:
                h = J[0][1]-J[1][0]
                need(8*abs(h)<=4*d**3)
                nonzero += int(h!=0)
            total += 1
        need(peak==q)
        if verbose:
            print('d,labels,length,maps,max pair rank:',d,q,n,q**(2*d),peak)
            if q==3:
                print('nonzero ternary gaps:',nonzero)
    return dict(id='NUM-VIEWS-049',kind='research',status='passed',cases_checked=total,
                description='Direct tape enumeration versus compressed sensors and binary rank recovery')


if __name__ == '__main__':
    print(check49(True))
