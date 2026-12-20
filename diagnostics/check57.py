"""Exact partition search. Python standard library."""
from collections import Counter
from itertools import product, combinations, permutations
from math import factorial, prod
from fractions import Fraction


def partitions(n, prefix=()):
    if len(prefix) == n:
        yield prefix
        return
    for a in range(max(prefix, default=-1)+2):
        yield from partitions(n, prefix+(a,))


def weight(signature):
    return prod(factorial(k) for k in Counter(signature).values())


def score(labels, terms, s):
    # Evaluate P(1) by collecting monomials and counting matching permutations.
    coeff = Counter()
    for seq in product(terms.items(), repeat=s):
        bits = sum((x for x, _ in seq), ())
        key = tuple(sorted(zip(labels, bits)))
        coeff[key] += prod(v for _, v in seq)
    return Fraction(sum(v*v*weight(k) for k,v in coeff.items()), weight(labels))


def discover(h, s):
    unit = [tuple(int(i == j) for i in range(h)) for j in range(h)]
    zero = (0,)*h
    probes = [{zero: 1, tuple(a+b for a,b in zip(u,v)): 1}
              for u,v in combinations(unit, 2)]
    survivors = []
    total = pure = 0
    for labels in partitions(h*s):
        total += 1
        if any(weight(list(zip(labels, x*s))) != weight(labels) for x in unit):
            continue
        pure += 1
        if all(score(labels, p, s) == s+1 for p in probes):
            survivors.append(labels)
    return total, pure, survivors


def reference(terms, s):
    # Independent direct symmetrization on column indices, no labels.
    grid = list(product(terms, repeat=s))
    acc = 0
    h = len(next(iter(terms)))
    perms = list(permutations(range(s)))
    for rows in grid:
        a = prod(terms[x] for x in rows)
        for ps in product(perms, repeat=h-1):
            acc += a*prod(terms.get((row[0],)+tuple(rows[p[i]][j]
                          for j,p in enumerate(ps,1)),0) for i,row in enumerate(rows))
    return Fraction(acc, factorial(s)**(h-1))


def check57(verbose=False):
    count = 0
    for h,s,total,pure,num in [(2,2,15,4,3),(2,3,203,25,9),(2,4,4140,225,29),
                               (3,2,203,8,4),(3,3,21147,125,13),(4,2,4140,16,5)]:
        a,b,found = discover(h,s)
        cheapest = min(found, key=lambda x: len(set(x)))
        if sum(len(set(x)) == h for x in found) != 1:
            raise AssertionError("nonunique minimum")
        if (a,b,len(found),cheapest) != (total,pure,num,tuple(range(h))*s):
            raise AssertionError((h,s,a,b,len(found),cheapest))
        count += 1
        if verbose:
            print(h,s,a,b,len(found),cheapest)
        for terms in [{(0,)*h:2,(1,)*h:-1,(0,)*(h-1)+(1,):3},
                      {tuple((i>>j)%2 for j in range(h)):v
                       for i,v in enumerate([1,-3,2,4])}]:
            target = reference(terms,s)
            for x in found:
                if score(x,terms,s) != target:
                    raise AssertionError((terms,x))
                count += 1
    # Finite side information examples, q=2, with rational Pythagorean directions.
    grid = [(Fraction(1),Fraction(0)),(Fraction(4,5),Fraction(3,5)),
            (Fraction(3,5),Fraction(4,5)),(Fraction(0),Fraction(1))]
    channel = [(x-u,v-y) for (x,y),(u,v) in zip(grid,grid[1:])]
    for a,b in product(range(10),repeat=2):
        if sum(max(a*x,b*y) for x,y in channel) != max(a*x+b*y for x,y in grid):
            raise AssertionError((a,b))
        count += 1
    return dict(id='NUM-SEARCH-057',kind='research',status='passed',cases_checked=count,
                description='Six partition searches, signed holdouts and finite feedback')


if __name__ == '__main__':
    print(check57(True))
