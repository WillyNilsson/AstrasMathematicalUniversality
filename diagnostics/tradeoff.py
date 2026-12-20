"""Finite exact diagnostics for the depth tradeoff and adversarial error."""
from fractions import Fraction
from itertools import combinations, product
from math import comb


def rows(B, d):
    for a in range(1, B + 1):
        for b in range(a, min(B, B+d-a)+1):
            row = [0]*B
            row[a-1] += 1
            row[b-1] += 1
            row[min(a+b, B)-1] -= 1
            mask = sum(1 << i for i,v in enumerate(row[:-1]) if v)
            yield mask, (a,b), row


def spans(subset):
    basis = {}
    for _, _, row in subset:
        v = list(map(Fraction,row))
        for i in sorted(basis):
            if v[i]:
                v = [x-v[i]*y for x,y in zip(v,basis[i])]
        if any(v):
            i = next(j for j,x in enumerate(v) if x)
            basis[i] = [x/v[i] for x in v]
    return len(row)-1 in basis


def search(B,d,limit):
    pool = list(rows(B,d))
    checked = 0
    survivors = 0
    for m in range(1,limit+1):
        for sub in combinations(pool,m):
            checked += 1
            seen = twice = 0
            for mask,_,_ in sub:
                twice |= seen & mask
                seen |= mask
            # A minimal representation uses every row with nonzero weight.
            if seen != twice:
                continue
            survivors += 1
            if spans(sub):
                return [q for _,q,_ in sub],checked,survivors
    assert checked == sum(comb(len(pool),m) for m in range(1,limit+1))
    return [],checked,survivors


def check_tradeoff():
    counts = 0
    for B, d, chain, total, kept in [
        (13, 1, [1,2,3,6,12,13], 2138409, 2536),
        (14, 1, [1,2,3,6,7,14], 4216422, 2935),
        (13, 2, [1,2,3,6,7], 368830, 423),
    ]:
        limit = 1 + ((B-1)//d).bit_length()
        found, checked, survivors = search(B, d, limit)
        if found or (checked, survivors) != (total, kept):
            raise AssertionError((B, d, found, checked, survivors))
        pool = {pair: (mask, pair, row) for mask, pair, row in rows(B,d)}
        chosen = [pool[d,B]]
        for i,k in enumerate(chain[1:], 1):
            pair = next((a*d,b*d) for a in chain[:i] for b in chain[:i]
                        if a <= b and a+b == k)
            chosen.append(pool[pair])
        if len(chosen) != limit+1 or not spans(chosen):
            raise AssertionError(chosen)
        counts += checked
        print(B, d, checked, survivors, 'minimum', len(chosen))

    inequalities = 0
    for B in range(1, 41):
        for d in range(1, B+1):
            q = (B+d-1)//d
            r = B-(q-1)*d
            # Integer arithmetic after multiplying the witness by r.
            v = [0]+[2*(r*(k//d)+min(k%d,r))-r for k in range(1,B+1)]
            if v[B] != (2*q-1)*r:
                raise AssertionError((B,d,v))
            for a in range(1,B+1):
                for b in range(1,min(B,B+d-a)+1):
                    if abs(v[a]+v[b]-v[min(a+b,B)]) > r:
                        raise AssertionError((B,d,a,b))
                    inequalities += 1
    print('noise inequalities', inequalities)

    # K(2,3) over F5. Normalize using the first row and first column.
    classes = {}
    for edges in product(range(1,5), repeat=6):
        x,y,z,u,v,w = edges
        key = (x*v*pow(y*u,-1,5)%5, x*w*pow(z*u,-1,5)%5)
        classes.setdefault(key,set()).add(edges)
    if len(classes) != 16:
        raise AssertionError(len(classes))
    for (a,b),group in classes.items():
        orbit = {(x,y,z,u,a*y*u*pow(x,-1,5)%5,b*z*u*pow(x,-1,5)%5)
                 for x,y,z,u in product(range(1,5),repeat=4)}
        if group != orbit:
            raise AssertionError((a,b))
    print('branching', len(classes), 'classes of 256')
    return {
        'id': 'NUM-DEPTH-020',
        'kind': 'research',
        'description': 'Query subsets, scaled noise inequalities and labeled line configurations',
        'cases_checked': counts + inequalities + 4096,
        'status': 'passed',
    }


if __name__ == '__main__':
    print(check_tradeoff())
