"""V69 exact cap arithmetic. Standard library only."""
from math import comb, isqrt


def suffix(m,d):
    n = 1<<d
    energy = m*(n-m)
    a = isqrt(energy//(n-1))
    a -= (a-m)%2
    if m%2==0:
        while a>=2:
            h = a+(m-a)%4
            g = a+(m+2-a)%4
            lower = min((n-1)*h*h,(n//2-1)*h*h+n//2*g*g)
            if lower<=energy:
                break
            a -= 2
    return (m+a)//2


def constants(row):
    # row j = binomial(r-1,j), implicitly zero beyond either endpoint
    peak = num = 0
    den = 1
    for a,b in zip(row+[0],[0]+row):
        peak = max(peak,a-b)
        if (a-b)**2*den>num*(a+b):
            num,den = (a-b)**2,a+b
    return peak,num,den


def caps(n,k,weighted=True,scale=None):
    N = 1<<k
    m = comb(n,n//2)//2
    row = [1]
    bounds = []
    for r in range(2,n-k):
        row = [x+y for x,y in zip(row+[0],[0]+row)]
        peak,num,den = constants(row)
        if peak*r>1<<r:
            raise AssertionError('peak')
        bounds.append((peak,num,den))
    for peak,num,den in reversed(bounds):
        energy = N*peak**2
        if weighted:
            energy = min(energy,m*num//den)
        err = (N*peak+scale-1)//scale if scale else 0
        m = (m+isqrt(energy)+err)//2
    out = [m]
    for d in range(k,7,-1):
        m = suffix(m,d)
        out.append(m)
    return out


def check69(verbose=False):
    for k,weighted,target in [
            (18,False,[43656,21922,11028,5561,2814,1430,732,378,197,104,56,30]),
            (17,True,[22009,11072,5583,2825,1436,734,378,197,104,56,30])]:
        got = caps(100,k,weighted)
        if verbose:
            print('k',k,'weighted',weighted,'caps',got)
        if got[-1]!=30 or (target is not None and got!=target):
            raise AssertionError(got)
    count = 2
    for d in range(1,5):
        n = 1<<d
        signs = [[1-2*((q&u).bit_count()%2) for u in range(n)] for q in range(1,n)]
        # Gray-order traversal updates the actual nonzero Walsh coefficients.
        w = [0]*(n-1)
        m = 0
        for i in range(1,1<<n):
            u = (i&-i).bit_length()-1
            step = 1-2*((i>>(u+1))&1)
            w = [v+step*s[u] for v,s in zip(w,signs)]
            m += step
            if (m+min(map(abs,w)))//2>suffix(m,d):
                raise AssertionError((d,i))
            count += 1
    return dict(id='NUM-WEIGHT-069',kind='research',status='passed',cases_checked=count,
                description='Candidate-weighted prefix and exhaustive small Walsh splits')


if __name__ == '__main__':
    print(check69(True))
