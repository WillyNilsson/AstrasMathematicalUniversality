"""V88, state-carrying joins. Exact finite checks over cyclic groups and S_3."""

from itertools import combinations, permutations, product

if __package__:
    from .line87 import require
else:
    from line87 import require


def attain(group, mul, inv, difference):
    # Test the set of allowable pairs, twin classes, and all basis updates.
    edges = [(x, y) for x in group for y in group if mul(inv(x), y) in difference]
    columns = {v: frozenset(u for u, y in edges if y == v) for v in group}
    blocks = {block: [v for v in group if columns[v] == block] for block in set(columns.values())}
    eta = {v: k for block in blocks.values() for k, v in enumerate(block)}
    inverses = {inv(d) for d in difference}
    t = sum({mul(h, a) for a in inverses} == inverses for h in group)
    require(all(len(block) == t for block in blocks.values()), "twin class sizes")
    states = {(x, eta[y]) for x, y in edges}
    require(len(states) == len(group) * t, "rank of state labels")
    expected = set(edges)
    for x, y in edges:
        outcomes = set()
        for u, v in edges:
            r = mul(x, u)
            s = blocks[columns[mul(x, v)]][(eta[y] + eta[v]) % t]
            outcomes.add((r, s))
            # The displayed C_d maps the input state to the surviving w_b.
            after = (mul(inv(x), r), (eta[s] - eta[y]) % t)
            require(after == (u, eta[v]), ("endpoint", x, y, u, v))
        require(outcomes == expected and len(outcomes) == len(edges), "permutation of edges")
    for r, s in edges:
        image = {(mul(inv(x), r), (eta[s] - k) % t) for x, k in states}
        require(image == states, "permutation of endpoint states")
    return len(edges)**2, len(states)


def all_differences():
    count = identities = 0

    def finite_group(group, mul, inv):
        nonlocal count, identities
        for size in range(1, len(group) + 1):
            for d in combinations(group, size):
                checked, _ = attain(group, mul, inv, d)
                count += 1
                identities += checked

    for n in range(1, 7):
        finite_group(list(range(n)), lambda x, y: (x + y) % n, lambda x: -x % n)
    finite_group(
        list(permutations(range(3))),
        lambda x, y: tuple(x[j] for j in y),
        lambda x: tuple(x.index(j) for j in range(3)),
    )
    return count, identities


def six_powers():
    ranks = []
    for n in range(1, 4):
        _, rank = attain(
            list(product(range(3), repeat=n)),
            lambda x, y: tuple((a + b) % 3 for a, b in zip(x, y)),
            lambda x: tuple(-a % 3 for a in x),
            set(product((1, 2), repeat=n)),
        )
        require(rank == 3**n, "six-pair endpoint rank")
        ranks.append(rank)
    return ranks


def rectangle_step():
    # Exhaust all target edge deletions keeping every column, and all
    # permutations chosen by the determinant step for a fixed first row.
    sets = [set(range(3)) - {s} for s in range(3)]
    choices = [[{i} for i in col] + [col] for col in sets]
    all_perms = list(permutations(range(3)))
    rectangle = max(sum(len(sets[s] & left) for s in right)
                    for left in sets for right in sets)
    require(rectangle == 3, "rectangle size")
    tests = admissible = 0
    for target in product(*choices):
        degrees = [len(t) for t in target]
        for dimension in (1, 2):
            for pi in product(all_perms, repeat=dimension):
                tests += 1
                # Check the proof's necessary support and dimension tests.
                total = 0
                for v in range(3):
                    chosen = [p[v] for p in pi]
                    rows = set().union(*(target[s] for s in chosen))
                    if len(rows) > 2 or any(chosen.count(s) * degrees[s] > 2 for s in chosen):
                        break
                    row_sum = sum(degrees[s]**2 for s in chosen)
                    require(row_sum <= 2 * rectangle, "per-column square estimate")
                    total += row_sum
                else:
                    admissible += 1
                    require(total == dimension * sum(d*d for d in degrees), "permutation sum")
                    require(total <= 3 * 2 * rectangle, "state dimension estimate")
                    if all(d == 2 for d in degrees):
                        require(dimension == 1, "full target needs twin columns")
    return tests, admissible


def check_states88(verbose=False):
    nr, assignments = all_differences()
    powers = six_powers()
    deletions, passing = rectangle_step()
    require((nr, assignments, powers, deletions, passing) ==
            (183, 55905, [3, 9, 27], 1134, 558), "finite join tests changed")
    if verbose:
        print(nr, assignments, powers, deletions, passing)
    return dict(id="NUM-STATES-088", kind="research", status="passed",
                cases_checked=assignments + sum(36**n for n in range(1, 4)) + deletions,
                description="V88 endpoint states on group joins and the all-column estimate")


if __name__ == "__main__":
    print(check_states88(True))
