"""Enumerate downward-closed families directly, then audit synthesized codes."""
from collections import Counter
if __package__:
    from .recovery76 import realize,encode
else:
    from recovery76 import realize,encode


def check76(verbose=False):
    n = 4
    masks = range(1<<n)
    parents = [[x^(1<<i) for i in range(n) if x>>i&1] for x in masks]
    families = 0
    for bits in range(1,1<<len(masks),2):
        good = {x for x in masks if bits>>x&1}
        if any(p not in good for x in good for p in parents[x]):
            continue
        families += 1
        fs = [x for x in masks if x not in good and all(p in good for p in parents[x])]
        c = realize(n,fs)
        states = [(x,j) for x in masks for j in range(c[x])]
        if min(c)<1 or max(c)>3 or len(states)!=32:
            raise AssertionError((fs,c))
        for a in masks:
            sizes = Counter(x&a for x,j in states)
            code = encode(c,a)
            if (a in good)!=all(v%2==0 for v in sizes.values()) or (code is None)!=(a not in good):
                raise AssertionError((fs,a))
            if code is not None:
                if set(code.values())!=set(range(32)) or set(code)!=set(states):
                    raise AssertionError('bijection')
                if len({(code[x,j]>>1,x&a) for x,j in states})!=16:
                    raise AssertionError('mixed answers')
    if families!=167:
        raise AssertionError(families)
    if verbose:
        print(families,'families including the empty target','x',len(masks))
    return dict(id='NUM-JOINT-076',kind='research',status='passed',cases_checked=families*len(masks),
                description='All nonvoid downward-closed families on four labels and all target sets')


if __name__=='__main__':
    print(check76(True))
