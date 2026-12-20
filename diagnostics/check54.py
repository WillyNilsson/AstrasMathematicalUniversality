"""Round 54 finite checks. No external dependencies."""
from collections import Counter
from itertools import product
from math import comb
from fractions import Fraction as Q


def words(h):
    # Marker 10 sits between data blocks. Addresses 0..1, pairs 2..5,
    # endpoints 6..9. Encode plus by parity bit zero.
    for seq in product(range(8),repeat=h):
        inner = []
        p = 0
        for z in seq:
            a,x = divmod(z,4)
            p ^= (x>>a)&1
            inner.extend((a,2+x,a))
        for u in range(4):
            yield (6+u,*inner,6+(u+(-1 if p else 1))%4)


def decode(w,h):
    i = w.index(10)+1
    bit = int(w[i] in (8,9))
    for j in range(h):
        a = w[i+1+3*j]
        bit ^= ((w[i+2+3*j]-2)>>a)&1
    return bit^int(w[i+1+3*h] in (6,9))


def views(W,rules,h):
    # Grant both addresses to the decoder.
    return Counter((rules[0][w[0]-6],rules[-1][w[-1]-6])+
                   tuple((w[3*j+1],rules[j+1][w[3*j+2]-2]) for j in range(h))
                   for w in W)


def benchmark(h):
    W = list(words(h))
    R = [w[::-1] for w in W]
    need(not set(W).intersection(R))
    B = len(W[0])+1
    for bit,law in enumerate((W,R)):
        for w in law:
            stream = ((10,)+w)*3
            for i in range(B):
                need(decode(stream[i:i+2*B-1],h)==bit)
    for i in range(B):
        counts = Counter(j//B for j in range(i,i+2*B-1) if j%B)
        need(sum(n==B-1 for n in counts.values())==1+int(i==1))
    rules = [(0,*tail) for tail in product(range(2),repeat=3)]
    hist = Counter()
    for seq in product(rules, repeat=h+2):
        a,b = views(W,seq,h),views(R,seq,h)
        diff = sum((a-b).values())
        hist[diff] += 1
        if seq[0]==seq[-1]:
            need(diff==0)
    need(Q(max(hist),len(W))==Q(1,2**h))
    return sum(hist.values()),hist[max(hist)],len(W)


def need(x):
    if not x:
        raise AssertionError('round 54 mismatch')


def capacity(S,T,r):
    m = max(S,T)
    while m<S+T and comb(2*(m+1)-S-T,m+1-S)<=r:
        m += 1
    return m


def barrier(n):
    from math import log,ceil
    b = log(n)
    f = [ceil(b*log(1+i/b)) for i in range(n+1)]
    k = 2*((f[n]+1)//2)
    t = 0
    while k**t<n**4:
        t += 1
    need(2*t<=n)
    for u in range(2,n+1):
        for i in range(1,u//2+1):
            r = k**min(t,i)
            need(capacity(f[i],f[u-i],r)>=f[u])
    return k+1,t,f[n]


def check54(verbose=False):
    cases = 0
    for n in (32,64,128,256,512):
        k,t,floor = barrier(n)
        cases += 1
        if verbose:
            print('length, alphabet, paired slots, capacity floor',n,k,t,floor)
    for h in (1,2):
        total,winners,size = benchmark(h)
        cases += total
        if verbose:
            print('h, words per law, schedules, winners, fixed TV, adaptive TV',
                  h,size,total,winners,Q(1,2**h),1)
    return dict(id='NUM-ARROW-054',kind='research',status='passed',cases_checked=cases,
                description='Capacity obstruction and direct binary playback schedules')


if __name__ == '__main__':
    print(check54(True))
