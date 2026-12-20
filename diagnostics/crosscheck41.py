"""Independent exact vertex enumeration. No imports from the proposed timing rule."""
from itertools import combinations, product
from fractions import Fraction as Q
from functools import lru_cache


@lru_cache(None)
def vertex_radius(shared):
    # Half-difference of two candidate trajectories: constraints +/- 1/8.
    best = Q(0)
    for active in combinations(shared, 3):
        for signs in product((-1, 1), repeat=3):
            rows = [[Q(1), Q(t), Q(t*t, 2), Q(z, 8)] for t, z in zip(active, signs)]
            for i in range(3):
                rows[i] = [x/rows[i][i] for x in rows[i]]
                for j in range(3):
                    if i != j:
                        rows[j] = [x-rows[j][i]*y for x, y in zip(rows[j], rows[i])]
            x, v, a = [row[-1] for row in rows]
            if all(abs(x+t*v+Q(t*t, 2)*a) <= Q(1, 8) for t in shared):
                best = max(best, abs(a))
    return best


def check_crosscheck41():
    scores = {plan: max(vertex_radius(t) for t in combinations(plan, 4))
              for plan in combinations(range(16), 6)}
    # Compare only after completing the independent search.
    if __package__:
        from .check_chaos41 import width
    else:
        from check_chaos41 import width
    for plan, radius in scores.items():
        prediction = Q(1, 2*min(width(S) for S in combinations(plan, 4)))
        if radius != prediction:
            raise AssertionError((plan, radius, prediction))
    best = min(scores.values())
    winners = [t for t in scores if scores[t] == best]
    print('Vertex minimum:', best, 'winners:', winners)
    if best != Q(1, 50) or winners != [(0, 1, 5, 10, 13, 15), (0, 2, 5, 10, 14, 15)]:
        raise AssertionError(winners)
    baseline = [scores[t] for t in [(0, 3, 6, 9, 12, 15), (0, 1, 2, 13, 14, 15),
                                    (0, 1, 7, 8, 14, 15), (0, 6, 7, 8, 9, 15)]]
    if baseline != [Q(1, 36), Q(1, 24), Q(1, 14), Q(1, 4)]:
        raise AssertionError(baseline)
    return dict(id='NUM-CROSSCHECK-041', kind='research', status='passed',
                description='Direct vertex search for bounded acceleration ambiguities',
                cases_checked=len(scores))


if __name__ == '__main__':
    print(check_crosscheck41())
