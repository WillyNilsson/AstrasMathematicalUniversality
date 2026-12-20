"""Exact V70 boundary checks, independent of NumPy."""
from math import comb
if __package__:
    from .check69 import caps, constants, suffix
else:
    from check69 import caps, constants, suffix


def check70(verbose=False):
    row = [1]
    for r in range(2,1001):
        row = [x+y for x,y in zip(row+[0],[0]+row)]
        peak,num,den = constants(row)
        if peak*r>2**r or num*num*r**3>256*den**2*4**r:
            raise AssertionError(r)
    for k,target in [(14,[1426,730,377,197,105,57,32,18]),
                     (15,[2474,1260,646,334,175,93,51,28,16])]:
        got = caps(1000,k,True,2**20)
        if verbose:
            print(k,got)
        if got!=target:
            raise AssertionError(got)
    if 16**2+15*64+48*16+64*4<=128*16:
        raise AssertionError('terminal energy')
    if [suffix(m,d) for m,d in [(8,6),(4,5),(2,4)]]!=[4,2,1]:
        raise AssertionError('last three queries')
    if (comb(1000,500)//2-1).bit_length()!=994:
        raise AssertionError('counting')
    return dict(id='NUM-LINEAR-070',kind='research',status='passed',cases_checked=1004,
                description='Binomial bounds, two rounded cap vectors, terminal and counting checks')


if __name__ == '__main__':
    print(check70(True))
