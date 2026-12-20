"""Enumerate the complete tail below five V71 transcript roots. NumPy 2."""
from math import comb
from random import Random
import numpy as np
if __package__:
    from .recovery71 import K,N,choose,tables
    from .check72 import certify
else:
    from recovery71 import K,N,choose,tables
    from check72 import certify


def roots():
    rng = Random(68)
    for i in range(5):
        ones = range(500) if i==0 else range(1,1000,2) if i==1 else rng.sample(range(1000),500)
        yield sum(1<<j for j in ones)


def audit(h):
    if h>>999:
        h ^= (1<<1000)-1
    slots = np.arange(N,dtype=np.uint32)
    weights = np.bitwise_count(slots).astype(np.int16)
    data = tables()
    transcript = 0
    for p in range(K,994):
        q = choose(next(data)[weights])
        reply = (((1<<p)|q)&h).bit_count()%2
        transcript = 2*transcript+reply
        weights += reply^(np.bitwise_count(slots&q)&1)
    expected = sum(int(count)*comb(5,j) for j,count in enumerate(np.bincount(weights)[495:501]))
    late = list(data)
    if len(late)!=4:
        raise AssertionError('pivot count')
    sizes = []
    cost = [0,0,0]
    def visit(w,i):
        if i<4:
            q = choose(late[i][w])
            bits = np.bitwise_count(slots&q)&1
            visit(w+bits,i+1)
            visit(w+(1-bits),i+1)
            return
        points = slots[(w==499)|(w==500)].tolist()
        sizes.append(len(points))
        shallow,deep,miss = certify(points,K)
        cost[0] += shallow
        cost[1] += deep
        cost[2] += miss
    visit(weights,0)
    if sum(sizes)!=expected or sum(cost[:2])!=expected:
        raise AssertionError('mass')
    return transcript,(expected,min(sizes),max(sizes),*cost)


def run():
    seen = set()
    expected = [(26387, 1643, 1662, 6381, 20006, 18), (26364, 1640, 1661, 6404, 19960, 23), (26461, 1643, 1665, 6307, 20154, 18), (26520, 1648, 1669, 6248, 20272, 22), (26574, 1645, 1675, 6194, 20380, 19)]
    for i,h in enumerate(roots()):
        transcript,result = audit(h)
        if result!=expected[i]:
            raise AssertionError(result)
        if transcript in seen:
            raise AssertionError('duplicate')
        seen.add(transcript)
        print(result,flush=True)


if __name__ == '__main__':
    run()
