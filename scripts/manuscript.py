#!/usr/bin/env python3
"""Generate research notes from the current Lean audit artifact."""

import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def main():
    # Always rebuild and re-audit; stale artifacts cannot promote a result.
    if "--use-current-audit" not in sys.argv:
        subprocess.run([sys.executable, str(ROOT / "scripts/verify.py")], cwd=ROOT, check=True)
    report = json.loads((ROOT / ".research-build/theorems.json").read_text())
    entries = report["theorems"]
    lines = ["# Mathematical universality — research notes", "",
             "Generated from the Lean theorem registry and current axiom audit.", "",
             "## Verified research results", ""]
    research = [e for e in entries if e['kind'] == 'research' and e['status'] == 'verified']
    if not research:
        lines += ["No verified research results have been registered yet.", ""]
    for entry in research:
        if entry.get("audit_status") != "passed":
            raise RuntimeError(f"Missing audit for {entry['id']}")
        lines += [f"### {entry['id']} — {entry['title']}", "", "```lean", entry['lean_statement'], "```", "",
                  f"Source: `{entry['module'].replace('.', '/')}.lean`.",
                  f"Transitive axioms: {', '.join(entry['axioms']) or 'none'}.", "", entry.get('notes', ''), ""]
    lines += ["## Open research problems", ""]
    for entry in entries:
        if entry["kind"] == "research" and entry["status"] != "verified":
            lines += [f"- **{entry['id']} — {entry['title']}** ({entry['status']}): {entry.get('notes', '')}"]
    lines += ["", "## Infrastructure verification", ""]
    for entry in entries:
        if entry["kind"] == "infrastructure":
            lines.append(f"- {entry['id']} — {entry['title']}: {entry.get('audit_status', entry['status'])}.")
    output = ROOT / ".research-build/research-notes.md"
    output.write_text("\n".join(lines) + "\n")
    print(output.relative_to(ROOT))


if __name__ == "__main__":
    main()
