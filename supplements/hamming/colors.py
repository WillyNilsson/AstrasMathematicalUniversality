"""Find colors for the supplied seed matrices by finite backtracking."""

from argparse import ArgumentParser
from itertools import combinations
import json
from pathlib import Path
from design import DATA


def palette(row):
    n = row["n"]
    cols = row["columns"]
    pairs = [[] for _ in range(1 << row["d"])]
    for t in row["targets"]:
        for i, j in combinations(range(n), 2):
            pairs[t ^ cols[i] ^ cols[j]].append((i, j))
    if not all(pairs):
        raise ValueError("The pair-sum template is incomplete.")
    # Once the last vertex of a candidate list is assigned, that list
    # must contain at least one pair with unequal colors.
    ready = [[] for _ in range(n)]
    for group in pairs:
        ready[max(j for _, j in group)].append(group)

    def visit(k, prefix):
        j = len(prefix)
        if j == n:
            return prefix
        # The next color is either one already seen or the next unused one.
        for color in range(min(k, max(prefix, default=-1)+2)):
            new = prefix + [color]
            if any(all(new[i] == new[l] for i, l in group) for group in ready[j]):
                continue
            result = visit(k, new)
            if result is not None:
                return result
        return None

    for k in range(2, n+1):
        result = visit(k, [])
        if result is not None:
            return result
    raise AssertionError("Distinct colors always suffice for a valid template.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--search", type=Path, help="Also compare the output of the C++ search.")
    args = parser.parse_args()
    if args.search:
        found = [json.loads(line) for line in args.search.read_text().splitlines()]
        if [r["n"] for r in found] != list(DATA):
            raise ValueError("Search returned a different list of lengths.")
        for row in found:
            if any(row[key] != DATA[row["n"]][key] for key in ("d", "columns", "targets")):
                raise ValueError(f"Different search output for n={row['n']}.")
        print("All supplied columns and targets reproduced.")
    for n, row in DATA.items():
        labels = palette(row)
        if labels != row["colors"]:
            raise ValueError(f"Different color assignment for n={n}.")
        print(n, "bits,", len(set(labels)), "colors", labels)
