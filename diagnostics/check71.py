"""V71 independent exact Pascal triangle audit. No NumPy needed."""
from math import comb, isqrt
if __package__:
    from .row71 import differences
    from .check69 import constants, suffix
else:
    from row71 import differences
    from check69 import constants, suffix


def check71(verbose=False):
    row = [1]
    stats = []
    scale = 2**20
    naddr = 2**15
    count = 0
    for r in range(2,985):
        row = [a+b for a,b in zip(row+[0],[0]+row)]
        center = max(row)
        f = differences(r,scale,2048)
        if len(f)!=r+1:
            raise AssertionError('row length')
        for j,(a,b,x) in enumerate(zip(row+[0],[0]+row,f)):
            if abs(x*center-scale*(a-b))>center or abs(x)>scale:
                raise AssertionError((r,j))
            count += 1
        stats.append((*constants(row),center))
    m = comb(1000,500)//2
    for peak,num,den,center in reversed(stats):
        err = (2*naddr*center+scale-1)//scale
        m = (m+isqrt(min(naddr*peak**2,m*num//den))+err)//2
    caps = [m]
    for d in range(15,7,-1):
        caps.append(suffix(caps[-1],d))
    if verbose:
        print(caps,count)
    if caps!=[2477,1262,648,336,176,94,51,28,16]:
        raise AssertionError(caps)
    return dict(id='NUM-WORD-071',kind='research',status='passed',cases_checked=count+1,
                description='Rounded differences checked against exact rows and suffix caps')


if __name__ == '__main__':
    print(check71(True))
