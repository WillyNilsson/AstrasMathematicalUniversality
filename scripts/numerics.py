#!/usr/bin/env python3
"""Run deterministic computational diagnostics with explicit failure reporting."""

import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from diagnostics.checks import run

if __name__ == "__main__":
    output = ROOT / ".research-build/numerics.json"
    output.parent.mkdir(exist_ok=True)
    output.unlink(missing_ok=True)
    checks = run()
    if not checks or any(check["status"] != "passed" for check in checks):
        raise RuntimeError("Numerical verification failed")
    output.write_text(json.dumps({"checks": checks}, indent=2) + "\n")
    print(f"Passed {len(checks)} diagnostic(s)")
