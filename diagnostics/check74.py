"""Replay witnesses on original inputs and independently count collisions."""
from collections import Counter
if __package__:
    from .recovery74 import search,tree
    from .check73 import POINTS
else:
    from recovery74 import search,tree
    from check73 import POINTS


def apply(x,g):
    i,j,k = g
    controls = (1<<i)|(1<<j)
    return x^(1<<k) if x&controls==controls else x


def path(x,t):
    word = ''
    while t is not None:
        q,a,b = t
        if not 0<q<128:
            raise AssertionError(q)
        bit = sum((x>>i)&1 for i in range(7) if q>>i&1)%2
        word += str(bit)
        t = b if bit else a
    return word


def check74(verbose=False):
    seen = set()
    hist = Counter()
    for gate,t,ys in search():
        i,j,k = gate
        if not (0<=i<j<7 and 0<=k<7 and k not in (i,j)) or gate in seen:
            raise AssertionError(gate)
        seen.add(gate)
        if ys!=[apply(x,gate) for x in POINTS] or t is False:
            raise AssertionError('change')
        if {path(y,t) for y in ys}!={format(j,'06b') for j in range(64)}:
            raise AssertionError('replay')
        counts = Counter(a^b for a in ys for b in ys if a!=b)
        if len(counts)!=127:
            raise AssertionError('fixed projection')
        hist[min(counts.values())] += 1
        # A separate strategy uses the new observable only on the first step.
        q = t[0]
        if not q>>k&1:
            raise AssertionError('root')
        for bit in (0,1):
            xs = [x for x in POINTS if (apply(x,gate)&q).bit_count()%2==bit]
            sub = tree(xs,range(1,128))
            if len(xs)!=32 or sub is False or len({path(x,sub) for x in xs})!=32:
                raise AssertionError('original parities')
        if verbose and len(seen)==1:
            print('first gate and mask',gate,q)
    if len(seen)!=105 or hist!={18:3,20:31,22:39,24:32}:
        raise AssertionError(hist)
    if verbose:
        print('minimum ordered collisions',sorted(hist.items()))
    return dict(id='NUM-CHANGE-074',kind='research',status='passed',cases_checked=len(seen),
                description='Replay two adaptive strategies and exclude six fixed parities per gate')


if __name__ == '__main__':
    print(check74(True))
