"""Compile arbitrary exact deadlines into a binary code by bottom-up pairing."""


def compile_code(n, demands):
    # demands[t-1][x] is the new label due at time t for state x.
    if n<1 or any(len(row)!=n for row in demands):
        raise ValueError('state count or label length')
    groups = [{x:0} for x in range(n)]
    for t in reversed(range(len(demands))):
        buckets = {}
        for g in groups:
            key = tuple(row[next(iter(g))] for row in demands[:t])
            buckets.setdefault(key,[]).append(g)
        groups = []
        bit = 1<<(len(demands)-1-t)
        for items in buckets.values():
            for i in range(0,len(items),2):
                block = items[i].copy()
                if i+1<len(items):
                    block.update((x,word|bit) for x,word in items[i+1].items())
                groups.append(block)
    return groups[0] if len(groups)==1 else None


def chain(k,omit=()):
    if k<2:
        raise ValueError('k >= 2')
    n = 1<<k
    blocks = [i for i in range(1,k) for _ in range((1<<(k-i))-int(i==k-1))]
    blocks += [k,k+1,k+2]
    rows = [[0 if t in omit or (i>t and t<k) else i for i in blocks]
            for t in range(1,k+1)]
    return rows+[[0]*n]


if __name__ == '__main__':
    for k in range(2,9):
        ok = [compile_code(1<<k,chain(k,[i])) is not None for i in range(1,k+1)]
        print(k,compile_code(1<<k,chain(k)) is not None,sum(ok))
