"""Compare bottom-up merging against direct root-question search."""
from itertools import product
from functools import lru_cache
if __package__:
    from .recovery79 import compile_code,chain
else:
    from recovery79 import compile_code,chain


def brute(n,rows):
    @lru_cache(None)
    def visit(t,xs):
        if len(xs)<=1:
            return True
        if t==len(rows) or len(xs)>1<<(len(rows)-t):
            return False
        for mask in range(1<<(len(xs)-1)):
            cells = [[xs[0]],[]]
            for i,x in enumerate(xs[1:]):
                cells[(mask>>i)&1].append(x)
            if all(len({rows[t][x] for x in c})<=1 and visit(t+1,tuple(c)) for c in cells):
                return True
        return False
    return visit(0,tuple(range(n)))


def audit(n,rows,expected):
    code = compile_code(n,rows)
    if (code is not None)!=expected:
        raise AssertionError((rows,expected))
    if code is None:
        return
    if set(code)!=set(range(n)) or len(set(code.values()))!=n:
        raise AssertionError('code')
    for t,row in enumerate(rows,1):
        seen = {}
        for x,w in code.items():
            p = w>>(len(rows)-t)
            if not 0<=p<1<<t or seen.setdefault(p,row[x])!=row[x]:
                raise AssertionError('deadline')


def check79(verbose=False):
    count = 0
    for n in range(2,7):
        labels = [(0,)+s for s in product(range(2),repeat=n-1)]
        for a,b in product(labels,repeat=2):
            rows = [a,b,[0]*n]
            audit(n,rows,brute(n,rows))
            count += 1
    for k in range(2,9):
        for i in range(k+1):
            audit(1<<k,chain(k,[i]),i!=0)
            count += 1
    if verbose:
        print(count,'schedules')
    return dict(id='NUM-DEADLINE-079',kind='research',status='passed',cases_checked=count,
                description='Root search versus pairing and minimal deadline conflicts')


if __name__=='__main__':
    print(check79(True))
