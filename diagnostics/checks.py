"""Deterministic infrastructure diagnostic; add research experiments here."""

from fractions import Fraction

from diagnostics.check_motion40 import check_motion40
from diagnostics.crosscheck40 import check_crosscheck40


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
    }, check_motion40(), check_crosscheck40()]
