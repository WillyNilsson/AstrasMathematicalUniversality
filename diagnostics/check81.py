"""Audit scores as conditional means of centered edge indicators."""
from collections import Counter
from itertools import combinations
if __package__:
    from .recovery81 import CELLS,weight
else:
    from recovery81 import CELLS,weight


def check81(verbose=False):
    edges = [(i,(i+d)%16,w) for i in range(16) for d,w in ((4,1),(5,2),(7,2))]
    scores = {}
    for c in CELLS:
        # 64 times the sum of squared conditional means, without square roots.
        direct = sum(w*(2*((i in c)+(j in c))-1)**2 for i,j,w in edges)
        if direct!=80+8*weight(c):
            raise AssertionError(c)
        scores[frozenset(c)] = weight(c)
    best = [c for c,v in scores.items() if v==9]
    if max(scores.values())!=9 or len(best)!=16:
        raise AssertionError('peak')
    cover = Counter(i for c in best for i in c)
    if cover!=Counter({i:4 for i in range(16)}):
        raise AssertionError('fractional cover')
    left = Counter()
    for a,b,c in combinations(best,3):
        rest = frozenset(range(16))-a-b-c
        if len(rest)==4:
            left[scores[rest]] += 1
    if left!={4:16}:
        raise AssertionError(left)
    witness = [(0,4,11,15),(1,6,8,13),(2,7,9,14),(3,5,10,12)]
    if len(set().union(*witness))!=16 or sum(scores[frozenset(c)] for c in witness)!=34:
        raise AssertionError('witness')
    if verbose:
        print('histogram',sorted(Counter(scores.values()).items()),'remainders',left)
    return dict(id='NUM-COVER-081',kind='research',status='passed',cases_checked=len(scores)+560+1,
                description='Edge-score identity, all triples of maximizing cells and a partition')


if __name__=='__main__':
    print(check81(True))
