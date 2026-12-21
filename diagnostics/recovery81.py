"""Look for a gap between a fractional cover and a partition on a 16-cycle."""
from itertools import combinations,product
from functools import lru_cache

N = 16
D = (0,0,0,1,2,0,2,0)
CELLS = list(combinations(range(N),4))


def distance(i,j):
    return min(abs(i-j),N-abs(i-j))


def weight(c,d=D):
    return sum(d[distance(x,y)-1] for x,y in combinations(c,2))


def optimum():
    @lru_cache(None)
    def visit(xs):
        if not xs:
            return 0,()
        options = []
        for tail in combinations(xs[1:],3):
            c = (xs[0],)+tail
            v,other = visit(tuple(i for i in xs if i not in c))
            options.append((weight(c)+v,(c,)+other))
        return max(options)
    return visit(tuple(range(N)))


def search():
    # Test the 455 cells through zero and translate only the maximizing cells.
    template = {c:[distance(x,y)-1 for x,y in combinations(c,2)] for c in CELLS if c[0]==0}
    for d in sorted(product(range(3),repeat=8),key=sum):
        if not any(d[::2]) or 2 not in d:
            continue
        scores = {c:sum(d[z] for z in zs) for c,zs in template.items()}
        high = max(scores.values())
        through = [c for c,v in scores.items() if v==high]
        if len(through)>32:
            continue
        masks = {sum(1<<((x+t)%N) for x in c) for c in through for t in range(N)}
        pairs = {x|y for x,y in combinations(masks,2) if not x&y}
        if not any(((1<<N)-1)^x in pairs for x in pairs):
            return d
    return None


if __name__ == '__main__':
    print('candidate',search())
    print('fixed optimum',optimum())
