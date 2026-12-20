"""Deterministic infrastructure diagnostic; add research experiments here."""

from fractions import Fraction

from diagnostics.check_blocks39 import check_blocks39
from diagnostics.crosscheck39 import check_crosscheck39


def run():
    # Compare independently calculated exact sums on a fixed range.
    checked = 0
    for n in range(1, 101):
        direct = sum((Fraction(1, k * (k + 1)) for k in range(1, n + 1)), Fraction())
        closed_form = Fraction(n, n + 1)
        if direct != closed_form:
            raise AssertionError(f"Telescoping sum mismatch at n={n}")
        checked += 1
    return [{
        "id": "NUM-INFRA-001",
        "kind": "infrastructure",
        "description": "Exact telescoping sum for n=1 through 100",
        "cases_checked": checked,
        "status": "passed",
    }, check_blocks39(), check_crosscheck39()]
