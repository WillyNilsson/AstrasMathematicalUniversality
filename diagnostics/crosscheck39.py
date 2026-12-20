"""Independent exact elimination baseline. No third-party libraries."""
from fractions import Fraction

if __package__:
    from .check_blocks39 import instance, packet, decode
else:
    from check_blocks39 import instance, packet, decode


def solve(readings):
    # Unknowns in row-major order. J sends e_i to e_(i+1) along each chain.
    edges = [(0, 1), (1, 2), (2, 3), (4, 5), (5, 6), (7, 8)]
    successor, predecessor = dict(edges), {b: a for a, b in edges}
    rows = []
    for i in range(10):
        for j in range(10):
            equation = {}
            if j in successor:
                equation[10*i+successor[j]] = 1
            if i in predecessor:
                equation[10*predecessor[i]+j] = -1
            rows.append((equation, 0))
    for x, y in readings:
        for i in range(10):
            rows.append(({10*i+j: t for j, t in enumerate(x) if t}, y[i]))
    pivots = {}
    for coeff, v in rows:
        a = {i: Fraction(t) for i, t in coeff.items()}
        v = Fraction(v)
        while a:
            j = min(a)
            scale = a[j]
            if j not in pivots:
                pivots[j] = ({i: t/scale for i, t in a.items()}, v/scale)
                break
            b, w = pivots[j]
            v -= w*scale
            for i, t in b.items():
                a[i] = a.get(i, 0)-scale*t
                if not a[i]:
                    del a[i]
        else:
            if v:
                raise AssertionError('inconsistent system')
    if len(pivots) < 100:
        return len(pivots), None
    ans = [0]*100
    for j in reversed(range(100)):
        row, value = pivots[j]
        ans[j] = value-sum(t*ans[i] for i, t in row.items() if i != j)
    return 100, [tuple(ans[j::10]) for j in range(10)]


def check_crosscheck39():
    ranks = [solve([])[0]]
    for seed in range(17):
        op = instance(seed)
        tests = [(packet(t), op(packet(t))) for t in range(4)]
        ref = solve(tests)[1]
        if seed == 0:
            ranks.extend(solve(tests[:i])[0] for i in range(1, 5))
        basis = [op(tuple(int(i == j) for j in range(10))) for i in range(10)]
        if ref != basis or decode([(t, y) for t, (_, y) in enumerate(tests)], 0) != ref:
            raise AssertionError(seed)
    print('Equation ranks, zero through four queries:', ranks)
    return dict(id='NUM-CROSSCHECK-039', kind='research', status='passed',
                description='Gaussian elimination with explicit commutation equations',
                cases_checked=17)


if __name__ == '__main__':
    print(check_crosscheck39())
