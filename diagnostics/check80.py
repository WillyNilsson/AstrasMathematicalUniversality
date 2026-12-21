"""Independent integer bounds via pair similarities and all cells through zero."""
from itertools import combinations
if __package__:
    from .recovery80 import W,audit
else:
    from recovery80 import W,audit


def check80(verbose=False):
    sim = [sum(w*(-1)**bin(q&x).count('1') for q,w in enumerate(W)) for x in range(16)]
    def score(c):
        return sum(sim[x^y] for x in c for y in c)*(64//len(c)**2)
    top,bound = audit()
    if bound!=17*64:
        raise AssertionError(bound)
    prev = {}
    count = 0
    for i,k in enumerate((2,4,8)):
        layer = {}
        scores = {}
        for tail in combinations(range(1,16),k-1):
            c = (0,)+tail
            scores[c] = score(c)
            layer[c] = scores[c]+(max(prev[(0,)+s] for s in combinations(tail,k//2-1)) if prev else 0)
            count += 1
        peak = max(scores.values())
        if peak!=(9,6,3)[i]*64 or [c for c,s in scores.items() if s==peak]!=top[2-i]:
            raise AssertionError(k)
        prev = layer
    if max(prev.values())!=bound:
        raise AssertionError('chain')
    for masks,target in [((1,10,9),(3,6,8)),((1,7,9),(3,5,9)),((7,9,1),(2,6,9))]:
        for t,v in enumerate(target,1):
            parts = {}
            for x in range(16):
                key = tuple(bin(x&q).count('1')%2 for q in masks[:t])
                parts.setdefault(key,[]).append(x)
            if len(parts)!=1<<t or any(len(c)!=16>>t or score(c)!=64*v for c in parts.values()):
                raise AssertionError((masks,t))
        count += 1
    if verbose:
        print('optimal cells',top,'sum bound',bound//64)
    return dict(id='NUM-FLAG-080',kind='research',status='passed',cases_checked=count,
                description='All cells through zero, nested bound and three attaining parity strategies')


if __name__ == '__main__':
    print(check80(True))
