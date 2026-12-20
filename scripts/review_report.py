"""Write a compact review packet from this run's evidence. No model or API calls."""
import json
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / ".research-build"


def read(name):
    return json.loads((OUT / name).read_text())


def proof_report():
    notes = sorted((ROOT / "research").rglob("*.md"))
    entries = read("theorems.json")["theorems"]
    checks = read("numerics.json")["checks"]
    lines = ["# Research review", "", "Commit " + (OUT / "commit.txt").read_text().strip(),
             "", "## Research claims", ""]
    for entry in entries:
        if entry["kind"] != "research":
            continue
        identifier = entry["id"]
        lines += [f"### {identifier} — {entry['title']}", "",
                  "Registry status — " + entry["status"], ""]
        if entry.get("audit_status") == "passed" and entry["status"] == "verified":
            lines += ["```lean", entry["lean_statement"], "```",
                      "Axioms — " + (", ".join(entry["axioms"]) or "none"), ""]
        else:
            lines += ["Open proof obligation. No verified declaration is attached.", ""]
        for note in notes:
            if re.search(r"(?<![\w-])" + re.escape(identifier) + r"(?![\w-])", note.read_text()):
                lines.append(f"- Mentioned in `{note.relative_to(ROOT)}`")
        lines += ["", entry.get("notes", ""), ""]
    if not any(e["kind"] == "research" for e in entries):
        lines += ["No research claims registered.", ""]
    lines += ["## Computational evidence", ""]
    for check in checks:
        lines.append(f"- {check['id']} ({check['kind']}) — {check['status']}, "
                     f"{check.get('cases_checked', 'unknown')} cases. {check.get('description','')}")
    lines += ["", "## Source notes", ""]
    for note in notes:
        lines.append(f"- `{note.relative_to(ROOT)}`")
    return lines


def reading_list():
    report = read("literature.json")
    lines = ["# Weekly reading list", "", "Search date " + report["searched_at"],
             "", "Coverage of searches since " + report["since"], ""]
    for row in report["coverage"]:
        lines.append(f"- {row['source']} / {row['query']} — {row['status']} "
                     f"({row.get('returned',row.get('error'))})")
    lines += ["", "Ranked by distinct matching searches, then source count and date. "
              "Counts indicate retrieval overlap only. Check each primary source before citing.", ""]
    works = sorted(report["results"], key=lambda w: (
        len(set(w["queries"])), len(set(w["sources"])), w.get("published") or ""), reverse=True)
    for work in works[:15]:
        lines += ["- " + work["title"], "  - " + work["url"],
                  "  - " + ", ".join(work["queries"]) + " / " + ", ".join(work["sources"])]
    return lines


if __name__ == "__main__":
    reports = {"review": proof_report, "reading": reading_list}
    mode = sys.argv[1]
    (OUT / (mode + ".md")).write_text("\n".join(reports[mode]()) + "\n")
