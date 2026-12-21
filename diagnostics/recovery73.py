"""Realize a specified seven-bit set inside the V71 observation model."""
from collections import Counter
if __package__:
    from .check73 import POINTS,spectrum
else:
    from check73 import POINTS,spectrum


def prefix(points):
    # A pair (q,b) forces the next pivot to b XOR parity(q & u).
    pivots = [(1<<i,1) for i in range(15)]
    for q,x in enumerate(spectrum(points)):
        pivots += [(q,int(x<0))]*abs(x)
    pivots += [(0,1)]*128
    for i in range(12,15):
        pivots += [(1<<i,0)]*2+[(0,1)]*2
    if len(pivots)>983 or (983-len(pivots))%2:
        raise AssertionError('budget')
    pivots += [(0,0),(0,1)]*((983-len(pivots))//2)
    return pivots


def verify(points):
    pivots = prefix(points)
    for p,(q,b) in enumerate(pivots,15):
        query = (1<<p)|q
        query |= (query.bit_count()%2)<<999
        if q>>15 or query.bit_count()%2 or b not in (0,1) or p>=998:
            raise AssertionError('query')
    multiplicity = Counter(pivots)
    feasible = []
    for u in range(1<<15):
        weight = u.bit_count()+sum(c*(b^((q&u).bit_count()%2))
                                   for (q,b),c in multiplicity.items())
        if weight in (499,500):
            feasible.append(u)
    if feasible!=sorted(x+(v<<7) for x in points for v in range(32)):
        raise AssertionError('realization')
    return len(feasible)


if __name__ == '__main__':
    for s in (POINTS,(0,),tuple(range(128)),tuple(range(37))):
        print(len(s),verify(s))
