"""Direct parity counts on original coordinates, independent of Walsh transforms."""
from functools import reduce
from operator import xor


def certify(points,d):
    if not 1024<len(points)<=2048 or len(set(points))!=len(points):
        raise AssertionError('size or duplicate')
    if min(points)<0 or max(points)>=1<<d:
        raise AssertionError('coordinate')
    counts = [0,0,0]
    def split(xs,depth,used):
        m = len(xs)
        if m==1:
            if depth not in (10,11):
                raise AssertionError('depth')
            counts[depth-10] += 1
            return
        best = m+1
        for q in range(1,1<<d):
            if q&used:
                continue
            left,right = [],[]
            for x in xs:
                (left,right)[(x&q).bit_count()&1].append(x)
            gap = abs(len(left)-len(right))
            if gap<best:
                best = gap
                chosen = q,left,right
                if gap<=1:
                    break
        if best>=m:
            raise AssertionError('no split')
        if best>1:
            if m%4!=2 or best!=2 or reduce(xor,xs):
                raise AssertionError((m,best))
            counts[2] += 1
        q,left,right = chosen
        child = used | (1<<(q.bit_length()-1))
        split(left,depth+1,child)
        split(right,depth+1,child)
    split(points,0,0)
    return counts


def check72():
    for m in range(2,2049):
        for gap in ([1] if m%2 else [0,2] if m>2 and m%4==2 else [0]):
            lo,hi = (m-gap)//2,(m+gap)//2
            if lo < 1<<((m.bit_length()-1)-1) or hi > 1<<((m-1).bit_length()-1):
                raise AssertionError((m,gap))
    xs = [0,1,2,4,8,15]
    if reduce(xor,xs) or {abs(sum((-1)**((q&x).bit_count()%2) for x in xs))
                          for q in range(1,16)}!={2}:
        raise AssertionError('six points')
    return dict(id='NUM-TAIL-072',kind='research',status='passed',cases_checked=2048,
                description='Child size brackets and a six-point obstruction. Full trees run separately.')


if __name__ == '__main__':
    print(check72())
