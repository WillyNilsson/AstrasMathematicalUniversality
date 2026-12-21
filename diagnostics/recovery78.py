"""Enumerate all nested transcripts on eight equiprobable states."""
from fractions import Fraction as F
from itertools import combinations,product


def halves(xs):
    for rest in combinations(xs[1:],len(xs)//2-1):
        a = (xs[0],)+rest
        yield a,tuple(x for x in xs if x not in a)


def trees():
    for first in halves(tuple(range(8))):
        for a,b in product(*(halves(cell) for cell in first)):
            yield first,a+b


def trace(partition,w):
    # State 2*j+b encodes category j and sign (-1)^b.
    result = F(0)
    for cell in partition:
        z = sum((-1)**(x&1) for x in cell)
        contrasts = [sum((-1)**((q&(x>>1)).bit_count()) for x in cell) for q in range(1,4)]
        result += (w*z*z+sum(c*c for c in contrasts))/(8*len(cell))
    return result


if __name__ == '__main__':
    w = F(3,2)
    pairs = [(trace(a,w),trace(b,w)) for a,b in trees()]
    front = sorted({p for p in pairs if not any(q!=p and q[0]>=p[0] and q[1]>=p[1] for q in pairs)})
    print('trees',len(pairs),'frontier',[(str(x),str(y)) for x,y in front])
    for m in (2,4,8):
        print('categories',2**m,'late gap if first optimal',str(2**(m-1)-w))
