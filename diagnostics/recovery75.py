"""Enumerate distinct balanced first questions admitting five ordinary parity levels."""
from itertools import combinations
if __package__:
    from .recovery74 import POINTS,tree
else:
    from recovery74 import POINTS,tree


def catalog():
    seen = set()
    for i,j in combinations(range(7),2):
        for q in range(1,128):
            if not (q & ~((1<<i)|(1<<j))):
                continue
            one = tuple(x for x in POINTS if ((x&q).bit_count()^((x>>i)&(x>>j)))&1)
            if len(one)!=32:
                continue
            zero = tuple(x for x in POINTS if x not in one)
            key = min(one,zero)
            if key in seen:
                continue
            seen.add(key)
            yield (i,j,q),one,all(tree(xs,range(1,128)) is not False for xs in (one,zero))


def evaluate():
    rows = []
    failed = 0
    for gate,one,ok in catalog():
        if not ok:
            failed += 1
            continue
        scores = tuple(2*sum(x>>i&1 for x in one)-sum(x>>i&1 for x in POINTS)
                       for i in range(7))
        rows.append((gate,scores))
    return rows,failed


if __name__ == '__main__':
    rows,failed = evaluate()
    print(len(rows),failed)
    for i in range(7):
        clean = [r for r in rows if r[1][i]==0]
        print(i,len(clean),max(clean,key=lambda r:abs(r[1][0]),default=None))
    print('raw best',[r for r in rows if abs(r[1][0])==max(abs(s[0]) for g,s in rows)][:5])
