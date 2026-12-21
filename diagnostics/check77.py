"""Compare the ordered code with independent exact partition optimization."""
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
if __package__:
    from .recovery77 import counts,code,losses,bound
else:
    from recovery77 import counts,code,losses,bound


def optimum(xs,L):
    # Distinguish copies by position. Anchor one copy to remove block order.
    N = len(xs)
    @lru_cache(None)
    def solve(ids):
        if not ids:
            return 0,0
        e = f = N*L*len(xs)
        for rest in combinations(ids[1:],L-1):
            block = (ids[0],)+rest
            labels = [xs[i] for i in block]
            a,b = solve(tuple(i for i in ids if i not in block))
            e = min(e,a+L-max(labels.count(x) for x in labels))
            f = min(f,b+2*sum((x^y).bit_count() for x in labels for y in labels))
        return e,f
    e,f = solve(tuple(range(N)))
    return Fraction(e,N),Fraction(f,N*L)


def check77(verbose=False):
    cases = 0
    for n in range(3,6):
        for b in range(1,6):
            B = 1<<b
            for a in range(1,B,2):
                xs = code(n,b,a)
                for j in range(n):
                    sizes = counts(n,b,a)
                    if any(m+sizes[x^(1<<j)]!=2*B for x,m in enumerate(sizes)):
                        raise AssertionError('proper marginal')
                for t in range(n,n+b+1):
                    L = 1<<(n+b-t)
                    if losses(xs,n,L)!=bound(B,a,L):
                        raise AssertionError((n,b,a,t))
                    cases += 1
    # The two-label and four-label optimization problems also test the
    # variance and error inequalities without assuming identity covariance.
    for xs,L,B,a in [(code(3,1,1),2,2,1),([0]*5+[1]*3+[2]*3+[3]*5,4,4,1),
                     ([0]*7+[1]+[2]+[3]*7,4,4,3),([0]*7+[1],2,4,3)]:
        if optimum(xs,L)!=bound(B,a,L):
            raise AssertionError((xs,L))
        cases += 1
    if verbose:
        print(cases,'cases including four independent partition optimizations')
    return dict(id='NUM-DELAY-077',kind='research',status='passed',cases_checked=cases,
                description='Trace and error profiles against code replay and partition optimization')


if __name__ == '__main__':
    print(check77(True))
