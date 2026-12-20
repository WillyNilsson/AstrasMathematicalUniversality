"""Standard library checks for V85."""
from fractions import Fraction as F
from itertools import combinations,product
if __package__:
    from .recovery85 import partitions,pair_values,noisy_trial,certify,recover_raw
else:
    from recovery85 import partitions,pair_values,noisy_trial,certify,recover_raw


def visibility():
    n = 8
    v = list(range(1,n-2))+[n*n,2*n*n]
    v.append(-sum(v))
    halves = [frozenset((0,)+tail) for tail in combinations(range(1,n),3)]
    for a in halves:
        def score(c,hard=False):
            raw = sum(1 if i in a else -1 for i in c)**2
            return F(sum(v[i] for i in c),10*n*n)**2 + (16*int(raw==16) if hard else raw)
        if recover_raw(n,score) not in (a,frozenset(range(n))-a):
            raise AssertionError('raw')
        for hard in (False,True):
            for i,j in combinations(range(n),2):
                swaps = sum(score(c,hard)!=score(c^{i,j},hard) for c in halves
                            if (i in c)!=(j in c))
                if swaps!=20:
                    raise AssertionError('visibility')
    return len(halves)*(1+2*28)


def walk():
    s = (1,1,-1,-1)*2
    h = (1,-1,1,-1)*2
    n = len(s)
    size = 2*n+1
    def signed(i,j,w):
        k = (j-i)%size
        return (1 if k<=n else -1)*w[min(k,size-k)-1] if k else 0
    count = 0
    for tail in combinations(range(1,n),3):
        c = (0,)+tail
        plus = {i+1 if i in c else size-i-1 for i in range(n)}
        labels = [0 if not x else 1 if x in plus else 2 for x in range(size)]
        masses = {}
        for i,j in product(range(size),repeat=2):
            if i==j:
                continue
            v = masses.setdefault((labels[i],labels[j]),[0,0,0])
            v[0] += 1
            v[1] += signed(i,j,s)
            v[2] += signed(i,j,h)
        def dot(a,b):
            return sum(F(v[a]*v[b],v[0]*2*n*size) for v in masses.values())
        denom = dot(2,2)
        actual = dot(1,1)-(dot(1,2)**2/denom if denom else 0)
        expected = 0 if sum(h[i] for i in c) else F(sum(s[i] for i in c),4)**2/n
        if actual!=expected:
            raise AssertionError('color flux')
        count += 1
    group = {0,1,4}
    def poly(word):
        # Propagate coefficients of the unnormalized path probability.
        masses = {i:[1] for i in range(size) if int(i not in group)==word[0]}
        for k,b in enumerate(word[1:]):
            nxt = {}
            for j in range(size):
                if int(j not in group)!=b:
                    continue
                new = [0]*(k+2)
                for i,row in masses.items():
                    if i!=j:
                        for t,value in enumerate(row):
                            new[t] += value
                            new[t+1] += value*signed(i,j,s)
                nxt[j] = new
            masses = nxt
        return tuple(map(sum,zip(*masses.values())))
    for length in range(2,8):
        for word in product(range(2),repeat=length):
            p = poly(word)
            if p[1] or (length<4 and p!=poly(word[::-1])):
                raise AssertionError('binary')
            count += 1
    f,b = poly((0,0,1,0)),poly((0,1,0,0))
    if tuple(x-y for x,y in zip(f,b))!=(0,0,0,48):
        raise AssertionError('cubic')
    return count+1


def check85(verbose=False):
    count = visibility()+walk()
    for k,total,gap in [(2,127,F(0)),(3,966,F(12,17))]:
        gaps = [abs(a-b) for p in partitions(8,k) for a,b in [pair_values(p)]]
        if len(gaps)!=total or max(gaps)!=gap:
            raise AssertionError('alphabet')
        count += total
    tested,worst = 0,F(0)
    for seed in range(10):
        obs,eps,true = noisy_trial(seed)
        result = certify(16,obs,eps)
        if result is None:
            raise AssertionError('no certificate')
        predict,radius2 = result
        for tail in combinations(range(1,16),7):
            c = frozenset((0,)+tail)
            if c in obs:
                continue
            error = abs(predict(c)-true(c))
            if error**2>radius2:
                raise AssertionError('outside certificate')
            worst = max(worst,error)
            tested += 1
    if verbose:
        print('held out',tested,'worst absolute error',worst,float(worst))
    return dict(id='NUM-OBSERVE-085',kind='research',status='passed',cases_checked=count+tested,
                description='Noisy certificates, visibility, position sensors and alphabet separation')


if __name__=='__main__':
    print(check85(True))
