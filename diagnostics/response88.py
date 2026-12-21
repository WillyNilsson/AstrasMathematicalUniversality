"""V88 global margin and local response checks. All comparisons use rationals."""

from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
from math import ceil, isqrt

if __package__:
    from .line87 import require
else:
    from line87 import require


@lru_cache(maxsize=None)
def primes_of(n):
    ps, d = [], 2
    while d*d <= n:
        if n % d == 0:
            ps.append(d)
            while n % d == 0:
                n //= d
        d += 1
    return tuple(ps+[n] if n > 1 else ps)


def abs_p(x, p):
    require(x != 0, "nonzero diagonal entry")
    value = 1
    while x % p == 0:
        value *= p
        x //= p
    return Q(1, value)


def exp_margin(ds):
    # G=1, lambda=2. Direct sums of scalars force H=log(len(ds)),
    # exp(P_p)=sum |d_i|_p^2 and exp(P_inf)=(sum |d_i|)^2.
    r = len(ds)
    answer = Q(sum(map(abs, ds))**2, r)
    for p in set().union(*(primes_of(abs(d)) for d in ds)):
        answer *= sum(abs_p(d, p)**2 for d in ds)/r
    return answer


def unit_sum(a, ds):
    return (a.denominator,)+tuple(a.numerator*d for d in ds)


def log_bounds(q):
    # 2 atanh(w), 0<=w<=1/3 after extracting powers of two.
    require(q > 0, "positive logarithm argument")
    if q < 1:
        lo, hi = log_bounds(1/q)
        return -hi, -lo
    n = 0
    while q > 2:
        n, q = n+1, q/2
    w = (q-1)/(q+1)
    lo = 2*sum(w**i/i for i in range(1, 24, 2))
    hi = lo + 2*w**25/(25*(1-w*w))
    if n > 0:
        l2, u2 = log_bounds(Q(2))
        lo, hi = lo+n*l2, hi+n*u2
    return lo, hi


def response_case(ds, p, k, target, sign):
    a = sign*(Q(p**k, 1+p**(5*k)) if target == 0 else Q(p**(2*k), 1+p**(3*k)))
    before = exp_margin(unit_sum(a, ds))
    after = exp_margin(unit_sum(p*a, ds))
    X = (sum(abs_p(d, p)**2 for d in ds), sum(map(abs, ds)))
    z = ((abs_p(a.numerator, p)/abs_p(a.denominator, p))**2, abs(a))
    r, b = (Q(1, p*p), Q(p)), (1, 2)
    ratio = Q(1)
    for i in (0, 1):
        y = z[i]*X[i]
        ratio *= ((1+y)/(1+r[i]*y))**b[i]
    require(before/after == ratio, "all other primes cancel after scalar clearing")
    t, u = target, 1-target
    require(z[u] <= (16 if t else 1)*z[t]**2, "isolating scalar")
    err = (1+r[t])*z[t]*X[t]**2/2
    denom = b[t]*(1-r[t])*z[t]
    err += b[u]*abs(1-r[u])*z[u]*X[u]/abs(denom)
    lo, hi = sorted(x/denom for x in log_bounds(before/after))
    require(X[t]-err <= lo <= hi <= X[t]+err, "rigorous first-moment interval")
    require((denom < 0) == bool(t), "sign at infinity")


def event_case(xs, cs, r, k):
    # Take b=1/log(2), shift sqrt(k)/b, c_i=b log(cs_i). Use z=4^(-ell)
    # so the first coordinate also allows a discrete target absolute value.
    factor = 2**isqrt(k)
    z = Q(1)
    while z*max(cs)**k*factor > 1:
        z /= 4
    m = [ceil(1/(z*c**k*factor)) for c in cs]
    y = z*sum(count*x**k for count, x in zip(m, xs))
    g = max(x/c for x, c in zip(xs, cs))**k/factor
    require(g <= y <= 2*len(cs)*g, "rounded threshold sum")
    l1, u1 = log_bounds((1+y)/(1+r*y))
    l2, u2 = log_bounds(1/r)
    cuts = [x/q for x, q in product((l1, u1), (l2, u2))]
    lo, hi = min(cuts), max(cuts)
    if max(x/c for x, c in zip(xs, cs)) <= 1:
        require(hi <= 2*len(cs)*max(1, r)/factor, "non-exceedance includes ties")
    else:
        require(lo >= 1-1/(g*min(1, r)), "strict exceedance")


def check_response88(verbose=False, full=False):
    counts = Counter()
    ds_list = [(1,), (2, -3), (2, 5, 6), (-9, 8, 3, 10)] if full else [(2, -3)]
    for ds in ds_list:
        a = exp_margin(ds)
        require(a >= 1 and a == exp_margin(tuple(-30*d for d in ds)), "scalar invariance")
        twice = tuple(d*e for d in ds for e in ds)
        require(exp_margin(twice) == a*a, "product")
        require(exp_margin((1, 1)) == 2, "one shared bit")
        counts["calibration"] += 1
        for p, k, target, sign in product((2, 3, 5) if full else (2,),
                                          range(1, 4) if full else (2,),
                                          (0, 1), (-1, 1)):
            response_case(ds, p, k, target, sign)
            counts["response"] += 1
    for xs in product((1, 2, 3) if full else (1, 2), repeat=2):
        for cs, r, k in product(((Q(3, 2), Q(3, 2)), (Q(1), Q(2))),
                                (Q(2), Q(1, 4)), (1, 4, 9, 16, 25) if full else (9,)):
            event_case(xs, cs, r, k)
            counts["event"] += 1
    laws = (((1, 1), (2, 2)), ((1, 2), (2, 1)))
    require(all(sorted(x[i] for x in laws[0]) == sorted(x[i] for x in laws[1])
                for i in (0, 1)), "matching individual laws")
    require([sum(a*b for a, b in law) for law in laws] == [5, 4], "mixed moment differs")
    require([sum(max(x) <= Q(3, 2) for x in law) for law in laws] == [1, 0],
            "joint distribution differs")
    counts["correlation"] += 1
    if verbose:
        print(counts)
    return dict(id="NUM-RESPONSE-088", kind="research", status="passed",
                cases_checked=sum(counts.values()),
                description="V88 exact rational diagonal margins, isolated responses, "
                            "rigorous log bounds, joint thresholds and a correlation control")


if __name__ == "__main__":
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--all-pairs", action="store_true")
    print(check_response88(True, parser.parse_args().all_pairs))
