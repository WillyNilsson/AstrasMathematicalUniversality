"""Round 67. Exact checks, standard library only."""
from fractions import Fraction as F
from itertools import product, permutations, combinations
from math import comb, isqrt
from random import Random


def first_stage(verbose):
    m = comb(100,50)//2
    for r in range(78,1,-1):
        a = [0]+[comb(r-1,i) for i in range(r)]+[0]
        peak = max(abs(x-y) for x,y in zip(a,a[1:]))
        m = (m+isqrt((1<<21)*peak**2))//2
    if m!=339225:
        raise AssertionError(m)
    caps = [m]
    for d in range(21,7,-1):
        m = (m+isqrt(m*((1<<d)-m)//((1<<d)-1)))//2
        caps.append(m)
    if m!=30:
        raise AssertionError(m)
    if verbose:
        print('after 77 to 91 queries',caps)


def small_tree(n,k):
    # Enumerate feasible completions directly and check all Walsh counts.
    allx = [sum(1<<j for j in c) for c in combinations(range(n-1),n//2)]
    def walk(p,w,xs):
        if p==n-2:
            if len(xs)!=sum(v in (n//2,n//2-1) for v in w):
                raise AssertionError('last bit')
            return 1
        def choose(i):
            return comb(n-p-2,i) if 0<=i<=n-p-2 else 0
        diff = [choose(n//2-v)-choose(n//2-v-1) for v in w]
        choices = []
        for q in range(1<<k):
            predicted = sum((-1)**((q&u).bit_count()%2)*t for u,t in enumerate(diff))
            observed = sum((-1)**(((q|(1<<p))&x).bit_count()%2) for x in xs)
            if predicted!=observed:
                raise AssertionError('split')
            choices.append((abs(predicted),q))
        q = min(choices)[1]
        return sum(walk(p+1,[v+(a^((q&u).bit_count()%2)) for u,v in enumerate(w)],
                        [x for x in xs if ((q|(1<<p))&x).bit_count()%2==a])
                   for a in range(2))
    return walk(k,[i.bit_count() for i in range(1<<k)],allx)


def graph_formula(n,edges,budget):
    # Edge values are log2 shear amplitudes. Use log2 axis scales in [0,budget].
    scores = []
    for size in range(2,n+1):
        for path in permutations(range(n),size):
            pairs = list(zip(path,path[1:]))
            if not all(e in edges for e in pairs):
                continue
            cost = sum(edges[e] for e in pairs)
            scores.append(F(cost-budget,size-1))
            end = (path[-1],path[0])
            if end in edges:
                scores.append(F(cost+edges[end],size))
    return max(scores)


def feasible(n,edges,budget,z):
    # Difference constraints via relaxation, independent of path enumeration.
    a = [0]*n
    for _ in range(n):
        old = a.copy()
        for (i,j),w in edges.items():
            a[j] = max(a[j],old[i]+w-z)
        if max(a)>budget:
            return False
    return a==old


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def residual(x,u):
    return [a-b*F(dot(x,u),dot(u,u)) for a,b in zip(x,u)]


def experiment(x,u,h):
    r = residual(x,u)
    v = residual(h,u)
    if not dot(v,v):
        return None
    # Fit the hidden coordinate first, then refit the visible nuisance direction.
    a = residual(x,h)
    b = residual(u,h)
    z = residual(a,b)
    actual = dot(r,r)-dot(z,z)
    naive = F(dot(r,h)**2,dot(h,h))
    overlap = F(dot(u,h)**2,dot(u,u)*dot(h,h))
    return actual,naive,overlap


def learn(data):
    # Conjecture actual*(1+sum c_j overlap^j)=naive. Search increasing degree.
    for degree in range(3):
        rows = [[a*t**j for j in range(1,degree+1)]+[b-a] for a,b,t in data]
        for j in range(degree):
            pivot = next((i for i in range(j,len(rows)) if rows[i][j]),None)
            if pivot is None:
                break
            rows[j],rows[pivot] = rows[pivot],rows[j]
            rows[j] = [v/rows[j][j] for v in rows[j]]
            for i in range(len(rows)):
                if i!=j:
                    rows[i] = [x-rows[i][j]*y for x,y in zip(rows[i],rows[j])]
        else:
            if all(row[-1]==0 for row in rows[degree:]):
                return [row[-1] for row in rows[:degree]]
    raise AssertionError('no fit')


def check67(verbose=False):
    first_stage(verbose)
    count = 1
    for n,k in [(8,3),(10,4),(12,4),(14,5)]:
        leaves = small_tree(n,k)
        if verbose:
            print('small n,k,prefix leaves',n,k,leaves)
        count += 1
    rng = Random(67)
    for n in range(2,7):
        for _ in range(50):
            edges = {(i,j):rng.randint(-3,3) for i,j in permutations(range(n),2)
                     if rng.randrange(3)==0}
            if not edges:
                edges[0,1] = 0
            budget = rng.randrange(6)
            score = graph_formula(n,edges,budget)
            if not feasible(n,edges,budget,score) or feasible(n,edges,budget,score-F(1,1000)):
                raise AssertionError('shear network')
            count += 1
    train = [experiment([0,1],[1,0],[0,1])]
    fit = learn(train)
    candidates = [(x,u,h) for x,u,h in product(list(product((0,1),repeat=2)),repeat=3)
                  if any(x) and any(u) and any(h)]
    for x,u,h in candidates:
        row = experiment(x,u,h)
        if row and row[0]!=row[1]:
            train.append(row)
            if verbose:
                print('rejected',fit,'counterexample',x,u,h,row)
            break
    fit = learn(train)
    if fit!=[-1]:
        raise AssertionError('correction')
    if verbose:
        print('new denominator coefficients',fit)
    count += 1
    for d in range(3,8):
        tested = 0
        while tested<100:
            x,u,h = [[rng.randrange(-5,6) for _ in range(d)] for _ in range(3)]
            if not any(u) or not any(h):
                continue
            row = experiment(x,u,h)
            if row:
                a,b,t = row
                if a*(1+fit[0]*t)!=b:
                    raise AssertionError('transfer')
                count += 1
                tested += 1
    return dict(id='NUM-REFIT-067',kind='research',status='passed',cases_checked=count,
                description='Prefix bounds and small trees, shear networks, refit correction')


if __name__ == '__main__':
    print(check67(True))
