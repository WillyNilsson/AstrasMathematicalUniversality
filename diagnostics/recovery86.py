"""Find the earliest odd reversal coefficient using exact reachable spans."""
from math import gcd


def delayed(n,channels=2):
    if channels<2:
        raise ValueError("use at least two colors")
    n -= channels-2
    if n<4:
        raise ValueError('need at least four sites')
    colors = [0]*(n-2)+[1,1]
    modes = [[2]*(n-2)+[2-n,2-n]]
    for i in range(1,n-2):
        modes.append([1]*i+[-i]+[0]*(n-i-1))
    modes.append([0]*(n-2)+[1,-1])
    t = n-4
    edges = [(i,i+1) for i in range(t+2)]+[(t+2,t)]
    k = [[sum(modes[a][i]*modes[b][j]-modes[b][i]*modes[a][j]
              for a,b in edges) for j in range(n)] for i in range(n)]
    extra = channels-2
    return ([row+[0]*extra for row in k]+[[0]*(n+extra) for _ in range(extra)],
            colors+list(range(2,channels)))


def matvec(k,v):
    return [sum(x*y for x,y in zip(row,v)) for row in k]


def first(k,colors):
    """Return one shortest word or None for exact reversal symmetry."""
    n = len(colors)
    labels = sorted(set(colors))
    if len(labels)<2 or len(k)!=n or any(len(row)!=n or sum(row) for row in k):
        raise ValueError('invalid colors or matrix')
    if any(k[i][j]!=-k[j][i] for i in range(n) for j in range(n)):
        raise ValueError('expected skew matrix')
    pivots = {}
    def independent(v):
        for p,row in pivots.items():
            if v[p]:
                v = [row[p]*x-v[p]*y for x,y in zip(v,row)]
                common = gcd(*v)
                if common:
                    v = [x//common for x in v]
        if not any(v):
            return False
        pivots[next(i for i,x in enumerate(v) if x)] = v
        return True

    frontier = []
    for a in labels:
        e = [n*int(c==a)-colors.count(a) for c in colors]
        if independent(e):
            frontier.append(((a,),e))
    while frontier:
        for i,(u,f) in enumerate(frontier):
            kf = matvec(k,f)
            for v,g in frontier[:i]:
                if sum(x*y for x,y in zip(kf,g)):
                    return u+v[::-1]
        nxt = []
        for u,v in frontier:
            kv = matvec(k,v)
            for a in labels:
                masked = [x if color==a else 0 for x,color in zip(kv,colors)]
                total = sum(masked)
                f = [n*x-total for x in masked]
                if independent(f):
                    nxt.append((u+(a,),f))
        frontier = nxt
    return None


if __name__ == '__main__':
    for n in (4,5,6,7,8,12,24):
        w = first(*delayed(n))
        print('sites',n,'order',len(w)-1,'word',''.join(map(str,w)))
    for channels in range(2,8):
        w = first(*delayed(9,channels))
        print('sites 9, labels',channels,'order',len(w)-1,'word',''.join(map(str,w)))
