"""Small binary coverings at distance two. Python 3 standard library only.

Run with no arguments to check all tables. A bit string lists the most
significant bit first. Column 0 is the rightmost bit. For a shortened
cover the original zero column is removed before indexing.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
DATA = {row["n"]: row for row in json.loads((HERE / "tables.json").read_text())}


class Cover:
    def __init__(self, base, shortened=False):
        rec = DATA[base]
        if rec["columns"][0] != 0:
            raise ValueError("This particular shortening requires a zero column.")
        original = rec["columns"]
        self.columns = original[int(shortened):]
        self.targets = set(rec["targets"])
        self.d = rec["d"]
        self.n = len(self.columns)
        self.shortened = shortened
        self.expected = rec["centers"] >> int(shortened)
        self.table = {}
        # Indices matter. Each ordered bit mask (i < j) specifies two real flips.
        for t in rec["targets"]:
            for i, j in combinations(range(base), 2):
                g = t ^ original[i] ^ original[j]
                mask = ((1 << i) | (1 << j)) >> int(shortened)
                self.table.setdefault(g, mask)
        if set(self.table) != set(range(1 << self.d)):
            raise ValueError("The pair-sum certificate misses a syndrome.")

    def syndrome(self, word):
        if not 0 <= word < 1 << self.n:
            raise ValueError("Wrong length")
        h = 0
        while word:
            low = word & -word
            h ^= self.columns[low.bit_length() - 1]
            word ^= low
        return h

    def contains(self, word):
        return self.syndrome(word) in self.targets

    def witness(self, word):
        return word ^ self.table[self.syndrome(word)]

    def centers(self):
        return [w for w in range(1 << self.n) if self.contains(w)]

    def check(self):
        centers = self.centers()
        if len(centers) != self.expected:
            raise AssertionError("Center count differs from the certificate.")
        # Direct word-level check, independent of witness-table lookup.
        weights = {1, 2} if self.shortened else {2}
        masks = [w for w in range(1 << self.n) if w.bit_count() in weights]
        counts = [0] * (1 << self.n)
        for c in centers:
            for mask in masks:
                counts[c ^ mask] += 1
        if not min(counts):
            raise AssertionError(("Uncovered word", counts.index(0)))
        members = set(centers)
        for w in range(1 << self.n):
            y = self.witness(w)
            if y not in members or (y ^ w).bit_count() not in weights:
                raise AssertionError(("Invalid witness", w, y))
        return dict(sorted(Counter(counts).items()))


def run_tests():
    checked = 0
    for base in sorted(DATA):
        for short in (False, True):
            code = Cover(base, short)
            counts = code.check()
            checked += sum(counts.values())
            label = "1 or 2" if short else "2 only"
            print(f"{code.n:2d} bits   distance {label}   {code.expected:3d} centers   "
                  f"witness counts {counts}")
    # Show that the linear benchmarks at codimensions 4, 5 and 6 are attained.
    # Both matrices contain two zero columns. Removing both gives an
    # ordinary ball cover for the length two below.
    for n, d, cols in (
        (9, 4, [0, 0, 6, 1, 4, 11, 8, 11, 0]),
        (12, 5, [0, 0, 19, 14, 8, 27, 3, 4, 21, 6, 26, 0]),
        (15, 6, [0, 0, 9, 16, 19, 20, 22, 24, 25, 33, 34, 40, 51, 61, 63]),
    ):
        for k in range(n, {4: 11, 5: 15, 6: 16}[d]):
            h = cols + [0] * (k - n)
            target = set(range(1 << d))
            if {x ^ y for x, y in combinations(h, 2)} != target:
                raise AssertionError("Linear exact benchmark failed")
            ordinary = h[2:]
            if {0, *ordinary} | {x ^ y for x, y in combinations(ordinary, 2)} != target:
                raise AssertionError("Linear ball benchmark failed")
    print(f"Passed all {checked} input words and all linear witnesses")
    return checked


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--base", type=int, choices=sorted(DATA), default=14,
                        help="Base length before any shortening")
    parser.add_argument("--short", action="store_true", help="Drop the zero column for a ball cover")
    parser.add_argument("--word", help="Find a witness for this binary string")
    parser.add_argument("--centers", action="store_true", help="List all center words")
    args = parser.parse_args()
    if args.word is None and not args.centers:
        run_tests()
        return
    code = Cover(args.base, args.short)
    if args.word is not None:
        if len(args.word) != code.n or set(args.word) - {"0", "1"}:
            parser.error(f"need exactly {code.n} binary digits")
        x = int(args.word, 2)
        y = code.witness(x)
        print(f"input  {x:0{code.n}b}")
        print(f"center {y:0{code.n}b}")
        print(f"mask   {x ^ y:0{code.n}b}")
        print(f"distance {(x ^ y).bit_count()}")
    if args.centers:
        for x in code.centers():
            print(f"{x:0{code.n}b}")


if __name__ == "__main__":
    main()
