"""Finite exact path-law checks with floating point logarithms. Standard library."""
from collections import defaultdict
from itertools import product
from math import log2, isclose
from fractions import Fraction as Q


def require(ok, detail):
    if not ok:
        raise AssertionError(detail)


def close(x, y):
    require(isclose(x, y, rel_tol=1e-10, abs_tol=1e-10), (x, y))


def entropy(weights):
    return -sum(float(w)*log2(float(w)) for w in weights if w)


def divergence(p, q):
    return sum(float(w)*log2(float(w/q[x])) for x, w in p.items())


def tv(p, q):
    return sum(abs(p[x]-q[x]) for x in p)/2


def reverse(x):
    return tuple(1-v for v in x[::-1])


def fold(x):
    return tuple(a ^ b for a, b in zip(x, x[1:]))


def path_checks():
    total = 0
    for p in (Q(1, 2), Q(3, 5), Q(4, 5), Q(9, 10)):
        rate = float(2*p-1)*log2(float(p/(1-p)))
        for n in range(1, 13):
            P = {x: p**sum(x)*(1-p)**(n-sum(x)) for x in product((0, 1), repeat=n)}
            R = {x: P[reverse(x)] for x in P}
            A, B = defaultdict(Q), defaultdict(Q)
            for x in P:
                require(fold(reverse(x)) == fold(x)[::-1], x)
                A[fold(x)] += P[x]
                B[fold(x)] += R[x]
            require(A == B and all(A[y] == A[y[::-1]] for y in A), n)
            close(divergence(P, R), n*rate)
            close(divergence(A, B), 0)
            cond = sum(float(w)*log2(float((w/A[fold(x)])/(R[x]/B[fold(x)]))) for x, w in P.items())
            close(cond, n*rate)
            success = sum(max(P[x], R[x]) for x in P)/2
            close(float(success), float((1+tv(P, R))/2))
            best_lift = sum(max(P[x], R[x]) for x in P if x[0] == 0)
            require(success == best_lift, (p, n))
            hidden = entropy(P.values())-entropy(A.values())
            close(hidden, 1-entropy([(P[x]+R[x])/2 for x in P])+entropy(P.values()))
            if p == Q(4, 5) and n in (1, 5, 11):
                print('steps', n, 'full success = lift success', float(success),
                      'folded success 0.5, hidden bits', round(hidden, 8), 'full KL bits', round(cond, 8))
            total += 1
    return total


def memory():
    cases = 0
    for r in (Q(1, 10), Q(1, 4), Q(1, 2)):
        for n in range(2, 7):
            P = {}
            for x in product((0, 1), repeat=n):
                for z in product((0, 1), repeat=n):
                    bad = sum(a != b for a, b in zip(x, z[1:]))
                    P[tuple(zip(x, z))] = Q(1, 2**(n+1))*r**bad*(1-r)**(n-1-bad)
            require(sum(P.values()) == 1, n)
            R = {x: P[x[::-1]] for x in P}
            close(divergence(P, R), (n-1)*float(Q(1, 2)-r)*log2(float((1-r)/r)))
            cases += 1
    return cases


def register():
    count = 0
    for n in range(2, 9):
        for p in (Q(1, 2), Q(9, 10)):
            P = {x: (p if x[0] else 1-p)/2**(n-1) for x in product((0, 1), repeat=n)}
            R = {x: P[x[::-1]] for x in P}
            close(divergence(P, R), float(p-Q(1, 2))*log2(float(p/(1-p))))
            for t in range(n+1):
                rotated = {x[t % n:]+x[:t % n]: w for x, w in P.items()}
                close(entropy(rotated.values()), entropy(P.values()))
                require(sum(w for x, w in rotated.items() if x[0]) == (p if t % n == 0 else Q(1,2)), t)
            count += 1
    return count


def check_arrow43():
    counts = [path_checks(), memory(), register()]
    print('Folded walks, asymmetric sensors, rotating registers:', counts)
    return dict(id='NUM-ARROW-043', kind='research', status='passed',
                description='Path likelihood, hidden sign, preparation and memory controls',
                cases_checked=sum(counts))


if __name__ == '__main__':
    print(check_arrow43())
