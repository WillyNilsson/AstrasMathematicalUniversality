"""V88, passing many polynomial tests with one array. Integer arithmetic."""
from collections import Counter
from itertools import combinations_with_replacement, product
from math import factorial, prod

if __package__:
    from .line87 import require
else:
    from line87 import require


def weights(n, tally):
    wanted = 2**n - 1
    # Include multisets of choices to avoid iterating over all n^n tuples.
    for a in combinations_with_replacement(range(n), n):
        w = sum(2**j for j in a)
        require((w == wanted) == (len(set(a)) == n), (n, a, w))
        tally["weights"] += 1


def bounds(n, T, B, L, tally):
    used = B
    for i in range(n):
        require(used == B*(L+1)**i, "pullback threshold")
        used += L*B*(L+1)**i
    require(used == B*(L+1)**n, "last threshold")
    a = L*used
    require(2**B >= max(n, T, n**n*T), "initial budget")
    # Upper bounds on the bits consumed by b, Q, C, C*Q.
    b = 1+B+n*a
    q = 1+n.bit_length()+b*2**n+a
    c = 1+B+n*q
    require(c+q <= a*(2+(n+1)*(3+2**n*(n+2))), (n, T, B, L))
    tally["budgets"] += 1


def staged(n, T):
    m = n**n*T
    rows = []
    for i in range(n):
        b = m+1
        rows.append((1, (-1)**i*b, b*b, 1))
        m *= b*b
    return rows


def sample(U, T):
    n = len(U)
    H = max(abs(z) for u in U for z in u)
    b = n**n*T*H**n+1
    Q = n*b**(2**n)*H+1
    C = T*Q**n+1
    V = tuple(sum(b**(2**i)*U[i][j] for i in range(n)) for j in range(len(U[0])))
    require(max(map(abs, V)) < Q, "peak")
    return tuple(C*v for v in V), b, V


def poly(U, D, T, tally):
    S, b, V = sample(U, T)
    n = len(U)
    pairs = []
    for d in range(n+1):
        for mono in combinations_with_replacement(range(len(D)), d):
            pairs.append((prod(S[i] for i in mono), prod(D[i] for i in mono)))
    # All coefficient vectors of l1 at most T. Repetition and
    # cancellation are allowed, so distinct lists may give the same row.
    for count in range(1, T+1):
        for support in combinations_with_replacement(range(len(pairs)), count):
            for signs in product((-1, 1), repeat=count-1):
                terms = list(zip((1,)+signs, support, strict=True))
                if not sum(s*pairs[j][0] for s, j in terms):
                    require(not sum(s*pairs[j][1] for s, j in terms), "polynomial")
                    if len(set(support)) == count:
                        tally["distinct vanishing"] += 1
                tally["signed lists"] += 1
    # Check the arithmetic of extraction, including mixed signs and collisions.
    for mono in product(range(3), repeat=n):
        digits = Counter()
        for a in product(range(n), repeat=n):
            digits[sum(2**j for j in a)] += prod(U[j][x] for j, x in zip(a, mono, strict=True))
        require(sum(abs(z) for z in digits.values()) < b, "absolute mass")
        require(sum(v*b**i for i, v in digits.items()) ==
                prod(V[x] for x in mono),
                "expansion")
        if len(set(mono)) == 1:
            require(digits[2**n-1] == factorial(n)*prod(u[mono[0]] for u in U), "mixed term")
        tally["expansions"] += 1


def check_repeat88(verbose=False, large=False):
    tally = Counter()
    for n in range(1, 12 if large else 8):
        weights(n, tally)
        for L in range(1, 20 if large else 7):
            for T in (2, 15, 101):
                bounds(n, T, (n**n*T).bit_length(), L, tally)
    for b in range(2, 19 if large else 9):
        u, d = (1, b, b*b), (1, 0, 1)
        for h in product(range(1-b, b), repeat=3):
            if sum(map(abs, h)) < b:
                require(not any(h) or sum(a*v for a, v in zip(h, u, strict=True)), "linear")
                tally["short rows"] += 1
        require(u[1]**2-u[0]*u[2] == 0 and d[1]**2-d[0]*d[2] == -1, "same factor")
        tally["quadratic failures"] += 1
    for n, T in ([(2, 4), (3, 3)] if large else [(2, 3), (3, 2)]):
        poly(staged(n, T), (1, 0, 1, 1), T, tally)
    require(tally["distinct vanishing"] > 0, tally)
    if verbose:
        print(dict(tally))
    return dict(id="NUM-REPEAT-088", kind="research", status="passed",
                cases_checked=sum(tally.values()),
                description="V88 binary weights, stage budgets, mixed polynomial tests "
                            "and quadratic failure on one linear substitute")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true")
    print(check_repeat88(True, parser.parse_args().large))
