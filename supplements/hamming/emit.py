"""Emit the small Lean certificates from tables.json, or compare them with the source."""

import argparse
from itertools import combinations
from pathlib import Path
from design import DATA

FILE = Path(__file__).resolve().parents[2] / "Astra" / "SmallCover.lean"
MARK = "-- Generated examples. See supplements/hamming/emit.py."


def witness_table(row):
    n, d = row["n"], row["d"]
    labels, cols = row["colors"], row["columns"]
    if len(labels) != n or len(cols) != n or min(labels) < 0:
        raise ValueError(f"Bad input at length {n}")
    table = {}
    for k, t in enumerate(row["targets"]):
        for i, j in combinations(range(n), 2):
            if labels[i] != labels[j]:
                table.setdefault(t ^ cols[i] ^ cols[j], (k, i, j))
    if set(table) != set(range(1 << d)):
        raise ValueError(f"Incomplete syndrome table at length {n}")
    return [table[z] for z in range(1 << d)]


def numbers(values):
    return ",".join(map(str, values))


def make_example(row):
    n, d, b = row["n"], row["d"], row["centers"]
    h = max(row["colors"])
    t = len(row["targets"])
    triples = ["(" + numbers(p) + ")" for p in witness_table(row)]
    table = ",\n  ".join(",".join(triples[i:i+8]) for i in range(0, len(triples), 8))
    return f"""namespace N{n}

def columns : Array ℕ := #[{numbers(row["columns"])}]
def targets : Array ℕ := #[{numbers(row["targets"])}]
def colors : Array ℕ := #[{numbers(row["colors"])}]

def rows : Array (ℕ × ℕ × ℕ) := #[
  {table}]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem checked : ∀ z : Fin (2^{d}), valid columns targets rows z.val = true := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem separated : ∀ z : Fin (2^{d}), validColors {h} colors rows z.val = true := by
  decide +kernel

/-- An exact distance two covering of {n} bits with at most {b} centers. -/
theorem exact{n} : ∃ C : Finset (Word {n}), Exact 2 C ∧ C.card ≤ {b} := by
  obtain ⟨C,cov,p⟩ := fromTable {d} columns targets rows checked
  refine ⟨C,cov,?_⟩
  change C.card * {2**d} ≤ {2**n} * {t} at p
  change C.card ≤ {b}
  omega

/-- Reuse {h+1} directions. Each block contains 2^v entries. -/
theorem scaled {{v n : ℕ}} (vp : 1 ≤ v) (labels : {h} ≤ 2^v) (fit : {n}*2^v ≤ n) :
    ∃ C : Finset (Word n), Exact 2 C ∧ C.card*({2**d}*(2^v)^2) ≤ 2^n*{t} :=
  fromColors {d} {h} columns targets colors rows checked separated vp labels fit

end N{n}
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="Update the generated block")
    args = parser.parse_args()
    current = FILE.read_text(encoding="utf-8")
    if current.count(MARK) != 1:
        raise ValueError("Missing or repeated generated block marker")
    prefix = current.partition(MARK)[0]
    sections = [make_example(row) for row in DATA.values()]
    for n, row in DATA.items():
        b = row["centers"] // 2
        sections.append(f"""/-- Puncture the smaller parity class of the length {n} example. -/
theorem ball{n-1} : ∃ D : Finset (Word {n-1}), Covers 2 D ∧ D.card ≤ {b} :=
  shorterBall (n:={n-1}) (r:=1) (m:={b}) N{n}.exact{n}
""")
    expected = prefix + MARK + "\n\n" + "\n".join(sections) + "\nend Astra.SmallCover\n"
    if args.write:
        FILE.write_text(expected, encoding="utf-8")
    elif expected != current:
        raise ValueError("The Lean certificates differ. Inspect the inputs before regenerating.")
    print("Matched", len(DATA), "Lean data sets and", sum(1 << r["d"] for r in DATA.values()),
          "two-color witnesses")


if __name__ == "__main__":
    main()
