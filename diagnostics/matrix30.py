"""Exact arithmetic checks for v30. The conductor and sign are external inputs."""
from math import isqrt, factorial, gcd, prod
from fractions import Fraction
from array import array
from itertools import combinations
from hashlib import sha256


def analytic():
    D=16769
    M=400000
    Q=10**22
    # pi/(4D), tight enough to certify the half value
    def exp_sum(x):
        return sum(x**i/factorial(i) for i in range(6))
    lo=Fraction(314159265358979323846,10**20*4*D)
    hi=lo+Fraction(1,10**20*4*D)
    left=Q//(exp_sum(hi)+hi**6/factorial(6)/(1-hi/7))
    right=Q//exp_sum(lo)+1
    spf=array('i',range(M+1))
    for p in range(2,isqrt(M)+1):
        if spf[p]==p:
            for n in range(p*p,M+1,p):
                if spf[n]==n:
                    spf[n]=p
    a=array('i',[0])*(M+1)
    a[1]=1
    for i in range(1,isqrt(M)+1,2):
        for j in range(2,isqrt(M-i*i)+1,2):
            p=i*i+j*j
            if spf[p]!=p or D%p==0:
                continue
            base=2*i if (p+1-2*i)%8==0 else -2*i
            ap=base*pow(-D,(p-1)//4,p)%p
            a[p]=ap if ap<=p//2 else ap-p
            if a[p]**2>4*p:
                raise AssertionError(p)
    lower=upper=Q
    acc=0
    for n in range(1,M+1):
        p=spf[n]
        if p!=n:
            a[n]=a[p]*a[n//p]-(p*a[n//(p*p)] if n%(p*p)==0 and (2*D)%p else 0)
        lower=lower*left//Q
        upper=(upper*right+Q-1)//Q
        acc+=a[n]*(lower if a[n]>=0 else upper)//n
    bound=Fraction(acc,Q)-Fraction(2*upper,Q-right)
    print('half-value lower',bound,float(bound))
    if bound <= 0:
        raise AssertionError(bound)
    return a



# Prime lists and primitive conic triples found by PARI/GP qfsolve.
CERTIFICATES = [
    ((17, 89, 257), [
        (647, 122, -1),
        (-45, 76, 1),
        (31, -152, -3),
        (-41, 214, 15),
    ]),
    ((17, 89, 257, 769, 1913), [
        (-810195, 205418, -1),
        (-114947, 309006, -1),
        (41761, -220646, -3),
        (22571, 194016, 5),
        (26223, 468398, 11),
        (-7381, 163836, 13),
    ]),
    ((17, 89, 257, 769, 1481, 1801, 8209), [
        (2574218953, -199218378, 1),
        (467380565, 351695122, 3),
        (-188562751, 1118569828, 3),
        (-91935089, 876153456, 5),
        (98383073, 1790689704, -11),
        (39074813, 975491032, 9),
        (28794003, 300703898, 19),
        (-21057333, 579748406, 61),
    ]),
    ((17, 89, 257, 769, 1481, 1801, 6529, 15121, 21577), [
        (42146998462875, -6220959310378, -1),
        (-2425643194217, -205330994364, -1),
        (-3229417506329, 19447202839646, 3),
        (1797692615027, -12146479237894, 9),
        (-821082564197, -16065996166422, -1),
        (-524469925229, -14089928270668, 3),
        (-307436818905, 2323801748714, 13),
        (-248403631101, -4828467638876, 37),
        (-91766643205, -6887095849134, 17),
        (84765834417, 8802196541284, -1),
    ]),
]



def require(condition, detail):
    if not condition:
        raise AssertionError(detail)


def prime(p):
    return p >= 2 and all(p % i for i in range(2, isqrt(p)+1))


def bit(a, p):
    s = pow(a, (p-1)//2, p)
    require(s in (1, p-1), (a, p))
    return int(s != 1)


def binary_rank(rows):
    masks = [sum(x << i for i, x in enumerate(row)) for row in rows]
    rank = 0
    while any(masks):
        pivot = max(masks)
        masks = [min(x, x ^ pivot) for x in masks]
        rank += 1
    return rank


def pairing(primes, triples):
    D = prod(primes)
    n = len(primes)+1
    require(len(triples) == n, D)
    for p in primes:
        require(prime(p) and p % 8 == 1, p)
    for p, q in combinations(primes, 2):
        require(bit(p, q) == bit(q, p) == 0, (p, q))
    M = []
    for u, (a, b, c) in zip((1, *primes), triples):
        v = D//u
        require(gcd(a, b, c) == 1 and u*a*a-2*b*b == v*c*c, (D, u))
        M.append([bit(u*a if v % p == 0 else -v*c, p) for p in primes])
    A = [[0]+M[0]] + [[M[0][i]]+[x ^ y for x, y in zip(row, M[0])]
                      for i, row in enumerate(M[1:])]
    require(all(row[i] == 0 for i, row in enumerate(A)) and A == list(map(list, zip(*A))), A)
    require(binary_rank(A) == n, A)
    # Independently enumerate the kernel, including the zero vector.
    for mask in range(1 << n):
        out = [sum(v for j, v in enumerate(row) if mask >> j & 1) % 2 for row in A]
        require(any(out) == bool(mask), (A, mask))
    print('D', D, 'rank', n, 'pairing rows', [''.join(map(str, row)) for row in A])
    return 1 << n


def check_matrix30():
    kernels = sum(pairing(*item) for item in CERTIFICATES)
    D = 16769
    p, q, a, b = 41, 409, 131, 14
    require(prime(p) and prime(q) and D == p*q == a*a-2*b*b, D)
    require(bit(p, q) == bit(q, p) == bit(a, p) == bit(a, q) == 0, D)
    require(all(pow(2, (l-1)//4, l) == l-1 for l in (p, q)), D)
    for l, order in [(3, 4), (5, 8), (17, 10)]:
        pts = 1+sum((y*y-x**3+4*D*x) % l == 0 for x in range(l) for y in range(l))
        require(pts == order, (l, pts))
    coeff = analytic()
    digest = sha256(','.join(map(str, coeff[1:])).encode()).hexdigest()
    require(digest == 'db97940a12af7048221721fe22789b80a40927b5839b3e26573c5638cd8033b6', digest)
    print('coefficient sha256', digest)
    return {'id': 'NUM-MATRIX-030', 'kind': 'research', 'status': 'passed',
            'description': 'Pairing kernel vectors, torsion point counts and L-series terms',
            'cases_checked': kernels+3+len(coeff)-1}


if __name__ == '__main__':
    print(check_matrix30())
