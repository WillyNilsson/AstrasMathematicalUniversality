"""Standard-library checks for v42. The separate Lorenz fit requires SciPy."""
from fractions import Fraction as Q
from itertools import product
from math import exp, log2, sqrt


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def mul(a, b):
    return tuple(tuple(sum(x*y for x, y in zip(row, col)) for col in zip(*b)) for row in a)


def transpose(a):
    return tuple(zip(*a))


def det(a):
    return a[0][0]*a[1][1]-a[0][1]*a[1][0]


def gram(blocks):
    terms = [mul(transpose(b), b) for b in blocks]
    return tuple(tuple(sum(t[i][j] for t in terms) for j in range(2)) for i in range(2))


def cocycles():
    count = 0
    steps = [((2, 1), (1, 1)), ((1, -1), (0, 2)), ((3, 0), (1, -1))]
    for word in product(steps, repeat=5):
        seq = [((1, 0), (0, 1))]
        for a in word:
            seq.append(mul(a, seq[-1]))
        start = det(gram(seq))
        for a in seq:
            d = Q(1, det(a))
            inv = ((a[1][1]*d, -a[0][1]*d), (-a[1][0]*d, a[0][0]*d))
            require(det(gram([mul(b, inv) for b in seq])) == start*d*d, (word, a))
            count += 1
    return count


def cat():
    a = ((2, 1), (1, 1))
    b = ((1, -1), (-1, 2))
    lam = (3+sqrt(5))/2
    count = 0
    for past, future in product(range(7), repeat=2):
        seq = [((1, 0), (0, 1))]
        for direction, n in [(a, future), (b, past)]:
            power = seq[0]
            for _ in range(n):
                power = mul(direction, power)
                seq.append(power)
        expected = sum(lam**(2*t) for t in range(-past, future+1))*sum(
            lam**(-2*t) for t in range(-past, future+1))
        require(abs(det(gram(seq))/expected-1) < 1e-10, (past, future))
        count += 1
    return count


def entropy():
    count = 0
    for weights, expected in [((2, 1, 1), 0), ((1, 2, 1), .25)]:
        for n in range(1, 7):
            probs = {}
            for path in product(range(3), repeat=n+1):
                mass = 1
                for a, b in zip(path, path[1:]):
                    mass *= weights[(b-a) % 3]
                probs[path] = mass/(3*4**n)
            h = -sum(v*log2(v) for v in probs.values())
            divergence = sum(v*log2(v/probs[u[::-1]]) for u, v in probs.items())
            require(abs(h-log2(3)-1.5*n) < 1e-10 and abs(divergence-expected*n) < 1e-10, n)
            count += 1
    return count


def lorenz():
    # Finite difference of a state-only forward integration, independent of SciPy.
    def rhs(state):
        x, y, z = state
        return 10*(y-x), x*(28-z)-y, x*y-8*z/3
    def add(x, y, f):
        return tuple(a+f*b for a, b in zip(x, y))
    def integrate(x):
        dt = .0005
        for _ in range(400):
            k1 = rhs(x)
            k2 = rhs(add(x, k1, dt/2))
            k3 = rhs(add(x, k2, dt/2))
            k4 = rhs(add(x, k3, dt))
            x = tuple(y+dt*(a+2*b+2*c+d)/6 for y, a, b, c, d in zip(x, k1, k2, k3, k4))
        return x
    for x in [(1., 1., 1.), (5., -4., 25.), (-8., -9., 27.)]:
        J = []
        for i in range(3):
            e = tuple(float(i == j) for j in range(3))
            hi, lo = (integrate(add(x, e, delta)) for delta in (1e-5, -1e-5))
            J.append([(a-b)/2e-5 for a, b in zip(hi, lo)])
        (a,b,c),(d,e,f),(g,h,i) = J
        volume = a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)
        require(abs(volume/exp(-41*.2/3)-1) < 1e-5, volume)
        z = integrate((-x[0], -x[1], x[2]))
        y = integrate(x)
        require(z == (-y[0], -y[1], y[2]), z)
    return 3


def check_time42():
    counts = [cocycles(), cat(), entropy(), lorenz()]
    print('Target shifts, torus windows, path laws, Lorenz starts:', counts)
    return dict(id='NUM-TIME-042', kind='research', status='passed',
                description='Gramian volume transport, two-sided expansion and entropy controls',
                cases_checked=sum(counts))


if __name__ == '__main__':
    print(check_time42())
