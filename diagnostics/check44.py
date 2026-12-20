"""Finite checks for the round 44 arguments. Standard library only."""
from fractions import Fraction as F
from itertools import product, combinations


def require(ok):
    if not ok:
        raise AssertionError('round 44 discrepancy')


def mass(edges, pi, word):
    for bit in word:
        v = [F(0)]*len(pi)
        for i, row in enumerate(edges):
            for dest, symbol in row:
                if bit == symbol:
                    v[dest] += pi[i]/len(row)
        pi = v
    return sum(pi)


def memory():
    cases = 0
    for e in product(list(product(range(2),repeat=2)),repeat=4):
        edges = [e[:2],e[2:]]
        a = sum(j==1 for j,_ in edges[0])
        b = sum(j==0 for j,_ in edges[1])
        pi = [F(b,a+b),F(a,a+b)] if a+b else [F(1,2)]*2
        for w in product(range(2),repeat=5):
            require(mass(edges,pi,w)==mass(edges,pi,w[::-1]))
        cases += 1
    edges = [[(0,1),(2,1)],[(2,0),(2,0)],[(1,1),(0,0)]]
    pi = [F(2,5),F(1,5),F(2,5)]
    for j in range(3):
        require(sum(pi[i]/2 for i,row in enumerate(edges) for dest,_ in row if dest==j)==pi[j])
    require(mass(edges,pi,[0,0,1,1])==F(3,40))
    require(mass(edges,pi,[1,1,0,0])==F(1,20))
    return cases+1


def check44():
    cases = memory()
    for d in product(range(-2,3), repeat=4):
        if sum(d)!=0:
            continue
        a,b = d[:2],d[2:]
        loss = sum(map(abs,d))-abs(sum(a))-abs(sum(b))
        require(loss==2*sum(min(sum(max(0,x) for x in g),sum(max(0,-x) for x in g))
                            for g in (a,b)))
        require((sum(a)==sum(b)==0)==(d[0]==-d[1] and d[2]==-d[3]))
        cases += 1
    for n in range(1,7):
        words = list(product(range(2),repeat=n))
        for mode,expected in [('parity',n),('count',n)]:
            labels = [sum(w)%2 if mode=='parity' else sum(w) for w in words]
            def works(idx):
                seen = {}
                for w,label in zip(words,labels):
                    key = tuple(w[i] for i in idx)
                    if seen.setdefault(key,label)!=label:
                        return False
                return True
            require(min(r for r in range(n+1) for idx in combinations(range(n),r)
                        if works(idx))==expected)
            require(len(set(labels))==(2 if mode=='parity' else n+1))
            cases += 1
    return dict(id='NUM-MEMORY-044',kind='research',status='passed',
                description='Finite sensors, cancellation and coordinate probes',cases_checked=cases)


if __name__ == '__main__':
    print(check44())
