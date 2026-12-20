"""Independent benchmark via exact vertices of observability constraints."""
from fractions import Fraction as Q
from itertools import product, combinations
from functools import lru_cache


@lru_cache(None)
def maximum_gap(shared):
    # Variables are differences of two initial positions and velocities.
    # A common valid sensor reading permits a gap at most 2*(1/8).
    best = [Q(0), Q(0)]
    for t, u in combinations(shared, 2):
        for i, j in product((-1, 1), repeat=2):
            dv = Q(j-i, 4*(u-t))
            dx = Q(i, 4)-t*dv
            if all(abs(dx+w*dv) <= Q(1, 4) for w in shared):
                best[0] = max(best[0], abs(dv))
                best[1] = max(best[1], abs(dx))
    return tuple(best)


def check_crosscheck40():
    opt = None
    winners = []
    pos_opt, pos_winners = None, []
    seen = 0
    for times in combinations(range(16), 6):
        # The two candidate states can each discard a different reading.
        # With one shared deletion the region is contained in a four-row region.
        gaps = [maximum_gap(kept) for kept in combinations(times, 4)]
        radius = max(v for v, x in gaps)/2
        position = max(x for v, x in gaps)/2
        if pos_opt is None or position < pos_opt:
            pos_opt, pos_winners = position, []
        if position == pos_opt:
            pos_winners.append(times)
        if times == (0, 3, 6, 9, 12, 15) and position != Q(7, 24):
            raise AssertionError(('position', position))
        if times == (0, 3, 6, 9, 12, 15) and radius != Q(1, 36):
            raise AssertionError(('uniform', radius))
        if opt is None or radius < opt:
            opt, winners = radius, []
        if radius == opt:
            winners.append(times)
        seen += 1
    if opt != Q(1, 52) or winners != [(0, 1, 2, 13, 14, 15)] or seen != 8008:
        raise AssertionError((opt, winners, seen))
    if pos_opt != Q(17, 104) or winners[0] not in pos_winners:
        raise AssertionError(pos_opt)
    print('Best position radius:', pos_opt, 'number of ties:', len(pos_winners))
    print('Independent vertex search:', seen, 'plans, best radius', opt, 'winners', winners)
    return dict(id='NUM-CROSSCHECK-040', kind='research', status='passed',
                description='Exact observability strip vertices over all six-time schedules',
                cases_checked=seen)


if __name__ == '__main__':
    print(check_crosscheck40())
