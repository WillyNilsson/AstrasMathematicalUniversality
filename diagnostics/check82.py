"""Out-of-sample Fisher trace prediction and a nuisance-refitting obstruction."""
from fractions import Fraction as F
from itertools import combinations,product
if __package__:
    from .recovery82 import design,learn,contribution,optima,canonical
    from .recovery80 import W
else:
    from recovery82 import design,learn,contribution,optima,canonical
    from recovery80 import W


def walsh(c):
    return F(sum(w*sum((-1)**((q&x).bit_count()) for x in c)**2
                 for q,w in enumerate(W) if w),len(c)**2)


def cycle(c):
    return sum(w*(F((i in c)+((i+d)%16 in c),len(c))-F(1,8))**2
               for i in range(16) for d,w in ((4,1),(5,2),(7,2)))


def nuisance():
    t = [1,2,4,-7]
    h = t+[-v for v in t]
    s = [1]*4+[-1]*4
    for tail in combinations(range(1,8),3):
        c = (0,)+tail
        raw = F(sum(s[i] for i in c),4)**2
        eff = raw if sum(h[i] for i in c)==0 else F(0)
        if (eff!=int(c==(0,1,2,3)) or abs(F(4,5)*raw-eff)>F(1,5)
                or abs(raw-F(1,8)-eff)>F(1,8)):
            raise AssertionError('refit')
    cube = [tuple(i+4*b for i,b in enumerate(bits))+(3,) for bits in product(range(2),repeat=3)]
    def delta(f):
        return sum((-1)**sum(x>=4 for x in c)*f(c) for c in cube)
    for i,j in combinations(range(8),2):
        if delta(lambda c:int((i in c)==(j in c))):
            raise AssertionError('third difference')
    if delta(lambda c:int(c==(0,1,2,3)))!=1:
        raise AssertionError('spike')


def graph_check():
    """Direct V81 certificate in edge weights. Condition on a half and complement."""
    if __package__:
        from .recovery81 import weight
    else:
        from recovery81 import weight
    states = frozenset(range(16))
    quarters = {}
    for c in combinations(range(16),4):
        s = frozenset(c)
        quarters[s] = weight(c),max(weight((c[0],x))+weight(tuple(s-{c[0],x})) for x in c[1:])
    def split(c):
        best = -1
        for t in combinations(sorted(c)[1:],3):
            a = frozenset((min(c),)+t)
            b = c-a
            z = quarters[a][0]+quarters[b][0]
            if z>best:
                best = z
                witness = a,b
        return best,witness
    table = {}
    example = None
    for t in combinations(range(1,16),7):
        a = frozenset((0,)+t)
        b = states-a
        u,v = split(a)
        y,z = split(b)
        w = weight(tuple(a))+weight(tuple(b))
        table[w] = max(table.get(w,-1),u+y)
        if w+2*(u+y)==120 and sum(quarters[c][1] for c in v+z)==16:
            example = v+z
    return table,example


def check82(verbose=False):
    plan = list(design(16))
    sampled = {c for c,*_ in plan}
    if len(sampled)!=105:
        raise AssertionError('design')
    count = 0
    for sensor in (walsh,cycle):
        # Both homogeneous models have opposite conditional means on halves.
        model = learn(16,plan,sensor)
        full,r = model
        if any(sum(v for e,v in r.items() if i in e) for i in range(16)):
            raise AssertionError('row sum')
        for tail in combinations(range(1,16),7):
            c = frozenset((0,)+tail)
            if c in sampled:
                continue
            if contribution(model,c)!=sensor(c):
                raise AssertionError(('held out',c))
            count += 1
        for k in (4,2):
            for c in combinations(range(16),k):
                if contribution(model,c)!=sensor(c):
                    raise AssertionError(('later cell',c))
                count += 1
        profile = optima(model)
        expected = ((0,3,6,9,9,12,15,17) if sensor is walsh else
                    tuple(F(i,16) for i in (0,14,37,50,76,90,113,126)))
        if profile!=expected:
            raise AssertionError(profile)
        count += 8
        if verbose:
            print('subset optima',profile)
            print(sensor.__name__,'full',full,'later cell maxima',
                  [max(contribution(model,c) for c in combinations(range(16),k)) for k in (4,2)])
    # Nonconstant score norms. Compare whole partitions only.
    xs = [-5,-4,-1,0,1,1,3,5]
    small = learn(8,list(design(8)),lambda c:F(sum(xs[i] for i in c),4)**2)
    if small[1]!=canonical(8,{(i,j):xs[i]*xs[j] for i,j in combinations(range(8),2)}):
        raise AssertionError('inhomogeneous')
    def pairings(rest):
        if not rest:
            yield ()
        else:
            for j in rest[1:]:
                for tail in pairings(tuple(i for i in rest[1:] if i!=j)):
                    yield ((rest[0],j),)+tail
    for pairs in pairings(tuple(range(8))):
        if sum(contribution(small,c) for c in pairs)!=sum(F(xs[i]+xs[j],2)**2 for i,j in pairs):
            raise AssertionError('partition')
        count += 1
    table,witness = graph_check()
    if (max(table)!=56 or max(table.values())!=34 or table[56]!=32 or
            max(w+2*v for w,v in table.items())!=120 or witness is None):
        raise AssertionError(table)
    if verbose:
        print('half weight to best quarter weight',sorted(table.items()))
        print('joint witness',witness)
    count += 6435
    nuisance()
    return dict(id='NUM-TRANSFER-082',kind='research',status='passed',cases_checked=count+35+28+1,
                description='Held-out half splits, later cells, unequal norms, refit and pair indicators')


if __name__ == '__main__':
    print(check82(True))
