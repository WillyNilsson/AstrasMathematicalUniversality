"""Independent filtered boundary reduction over F2. Run as a standalone script."""
from itertools import combinations

# The only shared input is the filtered simplicial complex.
if __package__:
    from .check_tests38 import filtration, persistent_rank, selective
else:
    from check_tests38 import filtration, persistent_rank, selective


def reduce_boundaries(data):
    order = sorted(data, key=lambda s: (data[s], len(s), s))
    positions = {s: i for i, s in enumerate(order)}
    columns, births = {}, set()
    for j, simplex in enumerate(order):
        faces = set() if len(simplex) == 1 else {
            positions[f] for f in combinations(simplex, len(simplex)-1)}
        if faces and max(faces) >= j:
            raise AssertionError('invalid face order')
        while faces and max(faces) in columns:
            faces ^= columns[max(faces)][0]
        if faces:
            columns[max(faces)] = (faces, j)
        elif len(simplex) == 2:
            births.add(j)
    result = []
    for i in births:
        start = data[order[i]]
        end = data[order[columns[i][1]]]-1 if i in columns else 8
        if start <= end:
            result.append((start, end))
    return sorted(result)


def check_crosscheck38():
    reference = reduce_boundaries(filtration())
    observed, calls = selective(8, persistent_rank)
    if reference != observed:
        raise AssertionError((reference, observed))
    print('Boundary reduction:', reference, 'matches all intervals, queries:', len(calls))

    return dict(id='NUM-CROSSCHECK-038', kind='research', status='passed',
                description='Filtered boundary reduction versus selective rank recovery',
                cases_checked=1)


if __name__ == '__main__':
    check_crosscheck38()
