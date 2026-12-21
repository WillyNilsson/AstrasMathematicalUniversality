"""Search all reversible single quadratic coordinate updates on V73."""
from itertools import combinations
if __package__:
    from .check73 import POINTS
else:
    from check73 import POINTS


def change(x,i,j,k):
    return x ^ ((((x>>i)&(x>>j))&1)<<k)


def tree(xs,allowed):
    if len(xs)==1:
        return None
    for q in allowed:
        left = [x for x in xs if (q&x).bit_count()%2==0]
        if len(left)*2!=len(xs):
            continue
        right = [x for x in xs if (q&x).bit_count()%2]
        a = tree(left,allowed)
        if a is False:
            continue
        b = tree(right,allowed)
        if b is not False:
            return q,a,b
    return False


def search():
    for k in range(7):
        for i,j in combinations([a for a in range(7) if a!=k],2):
            ys = [change(x,i,j,k) for x in POINTS]
            t = tree(ys,range(1,128))
            yield (i,j,k),t,ys


if __name__ == '__main__':
    winners = [(g,t[0]) for g,t,y in search() if t is not False]
    print(len(winners),winners[:5])
