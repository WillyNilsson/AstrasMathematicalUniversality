"""Cross-check optimal roots, efficient information and its divisibility barrier."""
from collections import Counter
from fractions import Fraction as F
if __package__:
    from .recovery75 import evaluate,POINTS
else:
    from recovery75 import evaluate,POINTS


def check75(verbose=False):
    rows,failed = evaluate()
    if failed or len(rows)!=404:
        raise AssertionError('catalog')
    ranks = Counter()
    seen = set()
    for (i,j,q),scores in rows:
        # Direct conditional means and least squares on the two report cells.
        cells = [[],[]]
        for x in POINTS:
            b = (bin(q&x).count('1')+int(bool(x&(1<<i)) and bool(x&(1<<j))))%2
            cells[b].append(x)
        key = tuple(min(cells))
        if list(map(len,cells))!=[32,32] or key in seen:
            raise AssertionError('partition')
        seen.add(key)
        means = [[F(sum(x>>l&1 for x in cell),32)-F(sum(x>>l&1 for x in POINTS),64)
                  for cell in cells] for l in range(7)]
        def dot(a,b):
            return sum(x*y for x,y in zip(a,b))/2
        s = means[0]
        raw = dot(s,s)
        for l,h in enumerate(means):
            if means[l][1]*64!=scores[l]:
                raise AssertionError('contrast')
            eff = raw-dot(s,h)**2/dot(h,h) if dot(h,h) else raw
            if eff!=(raw if scores[l]==0 else 0):
                raise AssertionError('refit')
        ranks[(abs(scores[0]),scores[1]==0)] += 1
    if sum(n for (v,c),n in ranks.items() if c)!=138 or max(ranks)!=(17,False) or ranks[17,False]!=3:
        raise AssertionError(ranks)
    if max(v for v,c in ranks if c)!=15 or any(s[3]==0 for _,s in rows):
        raise AssertionError('optimum')
    for l in (1,3):
        groups = Counter((x>>l&1,x&1) for x in POINTS)
        values = Counter()
        for (z,b),n in groups.items():
            values[b-F(groups[z,1],groups[z,0]+groups[z,1])] += n
        if not any(n%2 for n in values.values()):
            raise AssertionError('multiplicities')
        if verbose:
            print(l,values)
    if verbose:
        print(sorted(ranks.items()))
    return dict(id='NUM-REFIT-075',kind='research',status='passed',cases_checked=len(rows)+2,
                description='Exact score projections on recovery roots and two multiplicity tests')


if __name__ == '__main__':
    print(check75(True))
