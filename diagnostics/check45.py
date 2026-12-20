"""Exact integer checks. Each symbol matrix has common denominator D."""
from itertools import product


def require(x):
    if not x:
        raise AssertionError("round 45 check failed")


def matrices(d):
    # Orthogonal columns with squared norms d, 2, 6, 12, ...
    S = [[1]+[int(i<j)-j*int(i==j) for j in range(1,d)] for i in range(d)]
    R = list(zip(*S))
    h = [d]+[j*(j+1) for j in range(1,d)]
    require(all(sum(R[i][k]*S[k][j] for k in range(d))==h[i]*int(i==j)
                for i in range(d) for j in range(d)))
    D = 8*d**4
    M = []
    for bit in (0,1):
        edges = [(i,i+1,1-2*bit) for i in range(d-2)]
        edges += [(j,i,a) for i,j,a in edges]
        edges.append((d-2+bit,d-1-bit,1))
        M.append([[D//(2*d)+sum(S[i][k]*a*R[l][j] for k,l,a in edges)
                   for j in range(d)] for i in range(d)])
    require(min(x for m in M for row in m for x in row)>0)
    require(all(sum(sum(row) for row in rows)==D for rows in zip(*M)))
    require(all(sum(sum(col) for col in cols)==D for cols in zip(*map(lambda m:zip(*m),M))))
    require(all(sum(m[i][j]-m[j][i] for m in M)==0 for i in range(d) for j in range(d)))
    return M,D,h


def step(v,m):
    return tuple(sum(a*b for a,b in zip(v,col)) for col in zip(*m))


def check45():
    count = 0
    for d in range(3,8):
        M,D,h = matrices(d)
        paths = {'':(1,)*d}
        for n in range(1,2*d-1):
            paths = {w+str(b):step(v,m) for w,v in paths.items() for b,m in enumerate(M)}
            gaps = {w:sum(v)-sum(paths[w[::-1]]) for w,v in paths.items()}
            count += len(gaps)
            if n<2*d-2:
                require(not any(gaps.values()))
            else:
                from math import prod
                gap = d*h[0]*h[-1]*prod(h[1:-1])**2
                require(gaps['0'*(d-1)+'1'+'0'*(d-2)] == gap)
                i,j = '0'*(d-1),'0'*(d-2)+'1'
                def g(u,v):
                    return gaps[u+v[::-1]]
                require(g(i,j)==gap)
                for w,x in gaps.items():
                    u,v = w[:d-1],w[d-1:][::-1]
                    require(x*gap==g(i,u)*g(j,v)-g(i,v)*g(j,u))
                require(sum(abs(x) for x in gaps.values())==2**(n-1)*gap)
    # Two independent fair states in succession encode 00,01,10,11 as 0,1,2,0.
    table = [[0,1],[2,0]]
    pairs = [(table[i][j],table[j][k]) for i,j,k in product(range(2),repeat=3)]
    require(pairs.count((0,1))==1 and pairs.count((1,0))==1)
    require(pairs.count((1,2))==pairs.count((2,1)))
    # Alternate encoding merges 00 and 01 instead.
    table = [[0,0],[1,2]]
    pairs = [(table[i][j],table[j][k]) for i,j,k in product(range(2),repeat=3)]
    require(pairs.count((0,1))==1 and pairs.count((1,0))==2)
    # Round 44 stationary chain, transition matrix doubled, pi multiplied by 5.
    pi = [2,1,2]
    T = [[1,0,1],[0,0,2],[1,1,0]]
    out = [[1,None,1],[None,None,0],[0,1,None]]
    laws = [{},{}]
    for path in product(range(3),repeat=5):
        def weight(p):
            x = pi[p[0]]
            for i,j in zip(p,p[1:]):
                x *= T[i][j]
            return x
        require(weight(path)==weight(path[::-1]))
        for law,p in zip(laws,(path,path[::-1])):
            w = tuple(out[i][j] for i,j in zip(p,p[1:]))
            law[w] = law.get(w,0)+weight(path)
    require(laws[0]==laws[1] and laws[0][(0,0,1,1)]==6 and laws[0][(1,1,0,0)]==4)
    return dict(id='NUM-WORD-045',kind='research',status='passed',
                description='Exact word gaps, output encodings and reversible paths',
                cases_checked=count+2+3**5)


if __name__ == '__main__':
    print(check45())
