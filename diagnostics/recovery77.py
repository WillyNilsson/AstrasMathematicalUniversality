"""One ordered code for every deadline in the parity-perturbed family."""
from collections import Counter
from fractions import Fraction


def counts(n,b,a):
    B = 1<<b
    if n<3 or b<1 or a%2==0 or not 0<a<B:
        raise ValueError('require n>=3, b>=1, odd 0<a<2**b')
    return [B+(-1)**x.bit_count()*a for x in range(1<<n)]


def code(n,b,a):
    # The binary index is the transcript. Order groups x and x XOR 1 in pairs.
    return [x for x,m in enumerate(counts(n,b,a)) for _ in range(m)]


def losses(xs,n,L):
    if len(xs)%L:
        raise ValueError('partial block')
    error = trace = 0
    for start in range(0,len(xs),L):
        cell = xs[start:start+L]
        error += L-max(Counter(cell).values())
        for j in range(n):
            ones = sum((x>>j)&1 for x in cell)
            trace += 4*ones*(L-ones)
    return Fraction(error,len(xs)),Fraction(trace,L*len(xs))


def bound(B,a,L):
    r = a%L
    return Fraction(min(r,L-r),2*B),Fraction(2*r*(L-r),B*L)


if __name__ == '__main__':
    for a in (1,511):
        xs = code(3,10,a)
        for t in (3,4,12,13):
            err,loss = losses(xs,3,1<<(13-t))
            print('a',a,'t',t,'error',err,'trace loss',loss)
