"""Finite search for a conflict among three deadlines, then exact replay."""
from itertools import combinations
from random import Random

W = (0,3,0,0,0,0,0,2,0,2,1,2,0,0,2,0)


def search(limit=20000):
    # Filter by affine partitions. Full verification uses arbitrary cells.
    v = range(1,16)
    lines = sorted({tuple(sorted((a,b,a^b))) for a,b in combinations(v,2)})
    planes = [tuple(x for x in v if (x&q).bit_count()%2==0) for q in v]
    rng = Random(80)
    for i in range(limit):
        w = (0,3)+tuple(rng.randrange(3) for _ in range(14))
        def top(sets):
            vals = [sum(w[q] for q in s) for s in sets]
            high = max(vals)
            return [s for s,a in zip(sets,vals) if a==high]
        ls,ps = top(lines),top(planes)
        joint = [s for s in ls if any(set(s).issubset(p) for p in ps)]
        if (joint and not any(1 in s for s in joint) and
                any(1 in s for s in ls) and any(1 in p for p in ps)):
            return i+1,w
    return None


def cell64(cell,w=W):
    return sum(weight*sum(1-2*((q&x).bit_count()%2) for x in cell)**2
               for q,weight in enumerate(w) if weight)*(64//len(cell)**2)


def audit(w=W):
    levels = []
    for size in (8,4,2):
        levels.append({(0,)+s:cell64((0,)+s,w)
                       for s in combinations(range(1,16),size-1)})
    a,b,c = levels
    # Optimize the outer and inner cells independently given the middle.
    best = max(v+max(a[tuple(sorted(m+extra))] for extra in combinations(sorted(set(range(16))-set(m)),4))+max(c[0,x] for x in m[1:])
               for m,v in b.items())
    peaks = [max(z.values()) for z in levels]
    return [[s for s,v in z.items() if v==peak] for z,peak in zip(levels,peaks)],best


if __name__ == '__main__':
    print('fixed certificate',audit())
    print('independent affine candidate',search())
