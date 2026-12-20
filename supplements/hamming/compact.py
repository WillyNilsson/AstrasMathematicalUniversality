"""Verify or regenerate the finite Lean data for the shorter repair."""
from argparse import ArgumentParser
from pathlib import Path
from preparata import COMPACT, supplement_pairs


def table():
    pairs = supplement_pairs(COMPACT, 512)
    triples = [f"(0,{i},{j})" for i, j in pairs]
    rows = [",".join(triples[i:i+8]) for i in range(0, len(triples), 8)]
    return ("def columns : Array ℕ := #[" + ",".join(map(str, COMPACT)) + "]\n\n"
            "def rows : Array (ℕ × ℕ × ℕ) := #[\n  " + ",\n  ".join(rows) + "]\n\n")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    file = Path(__file__).resolve().parents[2] / "Astra" / "Compact.lean"
    source = file.read_text()
    start = source.index("def columns :")
    end = source.index("set_option maxHeartbeats", start)
    if args.write:
        file.write_text(source[:start]+table()+source[end:])
    if table() not in file.read_text():
        raise ValueError("The generated Lean table differs from the Python data.")
    print("The 512 repair rows and 41 columns agree with Compact.lean.")


if __name__ == "__main__":
    main()
