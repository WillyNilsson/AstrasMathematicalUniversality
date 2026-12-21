"""Synthesize a multiplicity table from minimal forbidden sets of coordinates."""


def realize(n, forbidden):
    fs = tuple(forbidden)
    if n<1 or any(not 0<f<1<<n for f in fs):
        raise ValueError('nonempty coordinate sets required')
    if any(f&g in (f,g) for i,f in enumerate(fs) for g in fs[:i]):
        raise ValueError('expected an antichain')
    odd = set()
    for f in fs:
        u = f
        while True:
            odd.symmetric_difference_update([u])
            if not u:
                break
            u = (u-1)&f
    if len(odd)%2:
        raise AssertionError('parity')
    counts = [2]*(1<<n)
    for j,u in enumerate(sorted(odd)):
        counts[u] += (1 if j%2 else -1)
    return counts


def encode(counts,mask):
    """Produce a code table in state order or None if a pair cannot be filled."""
    fibers = {}
    for u,m in enumerate(counts):
        for j in range(m):
            fibers.setdefault(u&mask,[]).append((u,j))
    if any(len(xs)%2 for xs in fibers.values()):
        return None
    return {x:i for i,x in enumerate(x for xs in fibers.values() for x in xs)}


if __name__ == '__main__':
    for fs in [(7,),(3,6)]:
        counts = realize(3,fs)
        print(fs,counts,[a for a in range(8) if encode(counts,a) is not None])
