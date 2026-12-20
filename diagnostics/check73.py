"""Finite witness found by local search. Verification is exhaustive."""
from collections import Counter

POINTS = (2,5,6,9,11,12,15,17,18,22,26,31,34,35,36,38,39,41,42,44,50,51,
          53,54,55,57,58,59,60,62,63,64,65,66,67,68,72,73,75,76,80,81,82,
          88,91,93,95,96,98,99,101,105,106,109,110,111,114,115,117,121,
          123,124,125,126)


def spectrum(points):
    return [sum(1-2*((q&u).bit_count()%2) for u in points) for q in range(128)]


def check73(verbose=False):
    if len(set(POINTS))!=len(POINTS) or len(POINTS)!=64 or not 0<=min(POINTS)<=max(POINTS)<128:
        raise AssertionError('witness')
    w = spectrum(POINTS)
    if min(map(abs,w))!=2 or sum(x*x for x in w)!=128*64:
        raise AssertionError(w)
    if verbose:
        print(sorted(Counter(w[1:]).items()),'L1',sum(map(abs,w)))
    count = 0
    for m in range(129):
        if 127*m*(128-m)>(998-30-12-128-m)**2:
            raise AssertionError(m)
        count += 1
    return dict(id='NUM-OBSTRUCTION-073',kind='research',status='passed',cases_checked=count+128,
                description='Nonzero spectrum of a 64-point set and affine prefix budgets')


if __name__ == '__main__':
    print(check73(True))
