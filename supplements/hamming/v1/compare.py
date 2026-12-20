"""Verify the relationship between the *two published source snapshots*.

Run in a clone with both revisions. Optionally supply the GitHub Actions
clean-build ZIP to compare the original receipts byte by byte.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import zipfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
PROOF = "1ef880bc19f2eaf11bf16ea9a3f9e82460e5bca9"
REPLAY = "a71370d8ede5dd55711c5b81d284b4e0a88cf5b5"
TREE = "d7c7b842b63dcfa2fbd125e92645d302552975ec"
PDF = "20e2b3c293e4bc2ecac55777b8adb915efefa221075e281fd4350a6d0660c988"
ZIP = "56d55e04bbc73de471aedea736c5b4655cb4fd0beae3f2f4e32970ccc2bdf7d5"
KEYS = dict(zip(
    ("finite-cover", "threshold", "exact-limit", "ball-limit", "ksv", "exact-rate", "ball-rate"),
    ("explicitBound", "thresholdGrowth", "exactAllLengths", "ballDensity_tendsto_one",
     "ksv", "exactRate", "ballRate")))


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def require(ok, message):
    if not ok:
        raise ValueError(message)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path)
    args = parser.parse_args()
    for commit in (PROOF, REPLAY):
        require(git("rev-parse", commit + ":Astra").decode().strip() == TREE, "Wrong Lean tree")
    git("diff", "--exit-code", PROOF, REPLAY, "--", "Astra", "Astra.lean", "*.lean",
        "lean-toolchain", "lakefile.toml", "lake-manifest.json", "research/axiom-policy.json",
        "research/theorems.json", "scripts/verify.py")
    print("Both revisions have identical proof inputs. Astra tree", TREE)
    pdf = git("show", REPLAY + ":paper/hamming.pdf")
    require(hashlib.sha256(pdf).hexdigest() == PDF, "Incorrect PDF digest")
    print("Repository PDF SHA-256", PDF)
    if args.archive:
        require(hashlib.sha256(args.archive.read_bytes()).hexdigest() == ZIP, "Wrong archive")
        with zipfile.ZipFile(args.archive) as z:
            for name in ("commit.txt", "lean-version.txt", "theorems.json", "independent-check.json"):
                require(z.read(".research-build/" + name) == (HERE / name).read_bytes(), name)
        print("All four archived files match the GitHub Actions ZIP")
    require((HERE / "commit.txt").read_text().strip() == PROOF, "Wrong proof snapshot")
    audit = json.loads((HERE / "independent-check.json").read_text())
    require(audit["sandboxed"] and audit["judgement"] == "accepted", "Overall judgement")
    checks = audit["report"]["kernel_reports"]
    require(len(checks) == 6 and all(c["judgement"] == "success" for c in checks.values()),
            "Kernel report")
    print("Successful kernel reports", ", ".join(sorted(checks)))
    entries = json.loads((HERE / "theorems.json").read_text())["theorems"]
    index = {x["declaration"]: x for x in entries}
    for key, name in KEYS.items():
        decl = "Astra.Hamming." + name
        entry = index[decl]
        require(entry["audit_status"] == "passed", key)
        require(set(entry["axioms"]) <= {"Classical.choice", "propext", "Quot.sound"}, key)
        require(entry["lean_statement"].startswith(decl + " "), key)
        print(key, entry["id"], decl)
    print("All seven mapped names occur in the audited declarations.")


if __name__ == "__main__":
    main()
