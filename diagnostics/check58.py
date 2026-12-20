"""Finite difference synthesis for real tensors. Standard library only."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod
if __package__:
    from .check57 import score
else:
    from check57 import score


def matchings(ports):
    if not ports:
        yield ()
        return
    for i in range(1, len(ports)):
        for more in matchings(ports[1:i]+ports[i+1:]):
            yield ((ports[0], ports[i]),)+more


def rename(edges, p, h):
    def port(x):
        return h*p[x//h]+x%h
    return tuple(sorted(tuple(sorted((port(a), port(b)))) for a,b in edges))


def points(edges, h, degree):
    flat = [None]*(degree*h)
    for i, (a,b) in enumerate(edges):
        flat[a] = flat[b] = i
    return [tuple(flat[j:j+h]) for j in range(0,len(flat),h)]


def synthesize(h, oracle):
    unit = (0,)*h
    ratio = oracle({unit:2})/oracle({unit:1})
    degree = next(k for k in range(1,7) if ratio == 2**k)
    remaining = set(matchings(tuple(range(h*degree))))
    size = len(remaining)
    classes = 0
    answer = {}
    while remaining:
        edges = min(remaining)
        orbit = Counter(rename(edges,p,h) for p in permutations(range(degree)))
        remaining.difference_update(orbit)
        classes += 1
        xs = points(edges,h,degree)
        delta = 0
        for mask in product((0,1), repeat=degree):
            sample = Counter(x for x,b in zip(xs,mask) if b)
            delta += (-1)**(degree-sum(mask))*oracle(sample)
        if delta:
            answer[edges] = Fraction(delta,orbit[edges])
    return size,classes,answer


def evaluate(edges, data):
    h = len(next(iter(data)))
    total = 0
    for rows in product(data,repeat=2*len(edges)//h):
        flat = sum(rows,())
        if all(flat[a] == flat[b] for a,b in edges):
            total += prod(data[row] for row in rows)
    return total


def check58(verbose=False):
    count = 0
    for h,s,expected in [(2,2,2),(2,3,3),(3,2,4)]:
        def oracle(data):
            return score(tuple(range(h))*s,data,s)
        size,classes,answer = synthesize(h,oracle)
        if verbose:
            print('slots, copies, matchings, orbits, active',h,s,size,classes,len(answer))
            for edges,w in answer.items():
                print(w, points(edges,h,2*s))
        if len(answer)!=expected or sum(answer.values())!=1:
            raise AssertionError(answer)
        count += 1
        for d in (2,3,7):
            data = {(0,)*h:1,(1,)*h:-2,(d-1,)*h:3,(0,)*(h-1)+(1,):2,
                    (1,)+(0,)*(h-1):-1}
            if sum(w*evaluate(e,data) for e,w in answer.items())!=oracle(data):
                raise AssertionError((h,s,d))
            count += 1
        if h==2 and s==3:
            # Search for a single surviving operation on all binary 2x2 inputs.
            short = list(answer)
            for x in product((0,1),repeat=4):
                data = dict(zip(product(range(2),repeat=2),x))
                short = [e for e in short if evaluate(e,data)==oracle(data)]
            if len(short)!=1:
                raise AssertionError(short)
            for d in range(1,5):
                data = {(i,i):1 for i in range(d)}
                if evaluate(short[0],data)!=oracle(data):
                    break
            if (d,evaluate(short[0],data),oracle(data))!=(3,9,10):
                raise AssertionError(d)
            if verbose:
                print('shortcut',points(short[0],2,6),'first identity failure',d,9,10)
            count += 1
    # Check the residual on all binary 3x3 matrices via Gram traces.
    for x in product((0,1), repeat=9):
        a = [x[i:i+3] for i in range(0,9,3)]
        g = [[sum(u*v for u,v in zip(row,col)) for col in a] for row in a]
        trace = sum(g[i][i] for i in range(3))
        square = sum(t*t for row in g for t in row)
        cube = sum(g[i][j]*g[j][k]*g[k][i] for i,j,k in product(range(3),repeat=3))
        det = sum((-1)**sum(p[i]>p[j] for i,j in combinations(range(3),2))*
                  prod(a[i][p[i]] for i in range(3)) for p in permutations(range(3)))
        if trace**3-3*trace*square+2*cube != 6*det**2:
            raise AssertionError(a)
        count += 1
    # Rational channel from V57. Brute force all deterministic coordinate selectors.
    f = ((1,1,3),(3,1,1))
    policies = list(product(range(2),repeat=3))
    for p in product(range(3),repeat=4):
        for shared in (False,True):
            def value(u,v):
                return sum(p[2*i+j]*sum(
                    (min(f[i][a],f[j][b]) if shared and a==b else
                     (0 if shared else f[i][a]*f[j][b]))
                    for a,b in product(range(3),repeat=2) if u[a]==i and v[b]==j)
                    for i,j in product(range(2),repeat=2))
            if shared and (p[1] or p[2]):
                continue
            best = max(value(u,v) for u,v in product(policies,repeat=2))
            arc = [(5,0),(4,3),(3,4),(0,5)]
            target = (max(p[0]*x+p[3]*y for x,y in arc) if shared else
                      max(sum(p[2*i+j]*u[i]*v[j] for i,j in product(range(2),repeat=2))
                          for u,v in product(arc,repeat=2)))
            if best != target:
                raise AssertionError((p,shared,best,target))
            count += 1
    return dict(id='NUM-SYNTH-058',kind='research',status='passed',cases_checked=count,
                description='Orbit synthesis, signed checks, shortcut failure and feedback')


if __name__ == '__main__':
    print(check58(True))
