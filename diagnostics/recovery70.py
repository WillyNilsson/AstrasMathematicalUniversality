"""1000-slot balanced two-block recovery. Requires NumPy >= 2.0."""
from math import comb,isqrt
from random import Random
from time import perf_counter
import numpy as np
if __package__:
    from .check69 import constants
else:
    from check69 import constants

K = 15
N = 1 << K
SCALE = 1 << 20


def tables():
    row = [comb(998-K,j) for j in range(999-K)]
    for r in range(999-K,1,-1):
        dif = [a-b for a,b in zip(row+[0],[0]+row)]
        peak,num,den = constants(row)
        table = np.zeros(1001,dtype=np.int64)
        for j,x in enumerate(dif[:501]):
            table[500-j] = (2*x*SCALE+peak)//(2*peak)
        yield table,peak,num,den
        row = [x*(r-1-j)//(r-1) for j,x in enumerate(row[:-1])]


def choose(f):
    # Conditional mean of squared Walsh imbalance, one mask bit at a time.
    q = 0
    while len(f)>1:
        a,b = np.split(f,2)
        q *= 2
        if a@b>0:
            f = a-b
            q += 1
        else:
            f = a+b
    if abs(int(f[0]))>isqrt(N*SCALE**2):
        raise AssertionError('imbalance')
    return q


def recover(ask,tables):
    slots = np.arange(N,dtype=np.uint32)
    weights = np.bitwise_count(slots).astype(np.int16)
    records = []
    cap = comb(1000,500)//2
    for p in range(K,998):
        table,peak,num,den = next(tables)
        q = choose(table[weights])
        query = (1<<p)|q
        reply = ask(query | ((query.bit_count()%2)<<999))
        records.append((p,q,reply))
        weights += reply^(np.bitwise_count(slots&q)&1)
        cap = (cap+isqrt(min(N*peak**2,cap*num//den))+(N*peak+SCALE-1)//SCALE)//2
    candidates = slots[(weights==499)|(weights==500)]
    if not 0<len(candidates)<=cap==2474:
        raise AssertionError('prefix')
    print('prefix',len(candidates),'cap',cap,end=' ')
    addresses = candidates.copy()
    coords = list(range(K))
    while len(candidates)>1:
        d = len(coords)
        if d<4:
            raise AssertionError('budget')
        f = np.zeros(1<<d,dtype=np.int32)
        f[addresses] = 1
        for j in range(d):
            a,b = np.split(f.reshape(-1,2<<j),2,axis=1)
            a[:],b[:] = a+b,a-b
        q = 1+int(np.argmin(np.abs(f[1:])))
        query = sum(1<<coords[i] for i in range(d) if q>>i&1)
        reply = ask(query|((query.bit_count()%2)<<999))
        ok = (np.bitwise_count(addresses&q)&1)==reply
        candidates,addresses = candidates[ok],addresses[ok]
        p = q.bit_length()-1
        coords.pop(p)
        addresses = (addresses&((1<<p)-1))|((addresses>>(p+1))<<p)
    i = int(candidates[0])
    x = i
    for p,q,reply in records:
        x |= (reply^((i&q).bit_count()%2))<<p
    return x|((500-int(weights[i]))<<998)


def run():
    rng = Random(68)
    for i in range(5):
        h = sum(1<<j for j in (range(500) if i==0 else range(1,1000,2) if i==1
                                else rng.sample(range(1000),500)))
        calls = []
        def ask(mask):
            if mask.bit_count()%2 or mask>>1000:
                raise AssertionError('invalid query')
            calls.append(mask)
            return (mask&h).bit_count()%2
        start = perf_counter()
        x = recover(ask,tables())
        if (x^h) not in (0,(1<<1000)-1) or len(calls)>995:
            raise AssertionError('recovery')
        print('queries',len(calls),'correct, seconds',round(perf_counter()-start,3),flush=True)


if __name__ == '__main__':
    run()
