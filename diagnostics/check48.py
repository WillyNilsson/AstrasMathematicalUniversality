"""Standard-library rational checks for round 48."""
from fractions import Fraction as F
from itertools import product, permutations


def need(x):
    if not x:
        raise AssertionError('round 48 discrepancy')


def tr(a):
    return list(zip(*a))


def mul(a,b):
    return [[sum(x*y for x,y in zip(r,c)) for c in tr(b)] for r in a]


def law(pi,M,w):
    v = [pi]
    for i in w:
        v = mul(v,M[i])
    return sum(v[0])


def validate(pi,M):
    n = len(pi)
    T = [[sum(m[i][j] for m in M) for j in range(n)] for i in range(n)]
    need(min(x for m in M for row in m for x in row)>=0)
    need(sum(pi)==1 and all(sum(row)==1 for row in T) and mul([pi],T)==[pi])


def gap(pi,M):
    validate(pi,M)
    return [[law(pi,M,(i,j))-law(pi,M,(j,i)) for j in range(len(M))]
            for i in range(len(M))]


def cycle(n,g):
    return [[g*(int((j-i)%n==1)-int((i-j)%n==1)) for j in range(n)] for i in range(n)]


def check48():
    M = [[[F(0)]*3 for _ in range(3)] for _ in range(4)]
    M[0][0][0],M[1][0][1] = F(2,3),F(1,3)
    M[1][1][2],M[2][1][2],M[3][2][0] = F(1,3),F(2,3),F(1)
    g = F(2,15)
    G = gap([F(3,5),F(1,5),F(1,5)],M)
    need(G==cycle(4,g))
    # A two-state witness for positive ternary circulation, with all four outputs
    # initially distinct for the balanced endpoint check.
    N = [[[F(0)]*2 for _ in range(2)] for _ in range(4)]
    for a,(i,j) in enumerate([(0,0),(0,1),(1,1),(1,0)]):
        N[a][i][j]=F(1,2)
    need(gap([F(1,2)]*2,N)==cycle(4,F(1,8)))
    L = [[[F(0)]*2 for _ in range(2)] for _ in range(3)]
    L[0][0][0],L[1][0][1],L[2][1][0] = F(2,3),F(1,3),F(1)
    L[0][0][0] -= F(2,15)
    L[1][0][0] = F(2,15)
    need(gap([F(3,4),F(1,4)],L)==cycle(3,g))
    counts = [0,0]
    for f in product(range(3),repeat=4):
        P = [[sum(G[i][j] for i,j in product(range(4),repeat=2) if f[i]==a and f[j]==b)
              for b in range(3)] for a in range(3)]
        need(P==cycle(3,P[0][1]) and abs(P[0][1]) in (0,g))
        counts[int(bool(P[0][1]))]+=1
    need(counts==[57,24])
    H = cycle(4,1)
    for i,j,k in product(range(4),repeat=3):
        need(abs(H[i][j]+H[j][k]+H[k][i])<=2)
    # Strictly positive two-state laws, identical through similarity.
    A = [[[F(1,12) + F(int(i==a//2 and j==a%2),6) for j in range(2)]
          for i in range(2)] for a in range(4)]
    S = [[F(9,10),F(1,10)],[F(1,10),F(9,10)]]
    I = [[F(9,8),F(-1,8)],[F(-1,8),F(9,8)]]
    B = [mul(mul(I,m),S) for m in A]
    pi = [F(1,2)]*2
    need(gap(pi,A)==gap(pi,B) and gap(pi,A)[0][1]!=0)
    need(all(B!=[[[m[i][j] for j in p] for i in p] for m in A]
             for p in permutations(range(2))))
    for w in product(range(4),repeat=4):
        need(law(pi,A,w)==law(pi,B,w))
    # Swap the first two letters and the last two. The even centered space
    # has dimension one, so use six symbols to test a rank-two cross block.
    for r in (1,2):
        even = [[1,1,-1,-1,0,0],[0,0,1,1,-1,-1]]
        odd = [[1,-1,0,0,0,0],[0,0,1,-1,0,0]]
        d = r+1
        T = [[1]+[int(i<j)-j*int(i==j) for j in range(1,d)] for i in range(d)]
        R = [[F(x,d if j==0 else j*(j+1)) for x in row]
             for j,row in enumerate(tr(T))]
        mats = []
        for a in range(6):
            J = [[F(0)]*d for _ in range(d)]
            J[0][0] = F(1,6)
            for i in range(r):
                J[0][i+1] = F(even[i][a],100)
                J[i+1][0] = F(odd[i][a],100)
            mats.append(mul(mul(T,J),R))
        mu = [F(1,d)]*d
        validate(mu,mats)
        for a,b in product(range(6),repeat=2):
            diff = law(mu,mats,(a,b))-law(mu,mats,(a^1,b^1))
            need(diff==F(sum(even[i][a]*odd[i][b] for i in range(r)),5000))
    return dict(id='NUM-GLUE-048',kind='research',status='passed',cases_checked=3+81+64+256+72,
                description='Cycle witnesses, ternary maps, triangle scores and similarity')


if __name__ == '__main__':
    print(check48())
