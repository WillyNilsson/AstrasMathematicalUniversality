#!/usr/bin/env python3
"""Validate the theorem registry, compile Lean, and audit transitive axioms."""

import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*")


def load_registry():
    data = json.loads((ROOT / "research/theorems.json").read_text())
    if data["schema_version"] != 1:
        raise ValueError("Unsupported theorem registry schema")
    entries = data["theorems"]
    ids, declarations = set(), set()
    for entry in entries:
        identifier = entry["id"]
        if identifier in ids:
            raise ValueError(f"Duplicate theorem ID: {identifier}")
        ids.add(identifier)
        if entry["status"] not in {"conjectured", "partial", "verified"}:
            raise ValueError(f"Unknown status for {identifier}")
        if entry["kind"] not in {"research", "infrastructure"}:
            raise ValueError(f"Unknown kind for {identifier}")
        if not entry["title"].strip():
            raise ValueError(f"Missing title for {identifier}")
        if entry["status"] == "verified":
            module, declaration = entry["module"], entry["declaration"]
            if not NAME.fullmatch(module) or not NAME.fullmatch(declaration):
                raise ValueError(f"Invalid Lean identifier for {identifier}")
            if not module.startswith("Astra.") or not declaration.startswith("Astra."):
                raise ValueError(f"Verified declarations must belong to Astra: {identifier}")
            if not (ROOT / (module.replace(".", "/") + ".lean")).is_file():
                raise ValueError(f"Unknown source module for {identifier}")
            if declaration in declarations:
                raise ValueError(f"Duplicate declaration: {declaration}")
            declarations.add(declaration)
    return entries


def lean_output(source):
    with tempfile.TemporaryDirectory(dir=ROOT / ".research-build") as directory:
        path = Path(directory) / "Audit.lean"
        path.write_text(source)
        proc = subprocess.run(["lake", "env", "lean", str(path)], cwd=ROOT, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise RuntimeError(f"Lean audit failed:\n{proc.stdout}")
    return proc.stdout


def audit(entry, allowed):
    declaration = entry["declaration"]
    output = lean_output(f"import {entry['module']}\nimport Lean\nset_option warningAsError true\n"
                         f"open Lean Elab Command in\nrun_cmd do\n"
                         f"  let env ← getEnv\n"
                         f"  let some (.thmInfo _) := env.find? `{declaration} | throwError \"Not a theorem\"\n"
                         f"  let some idx := env.getModuleIdxFor? `{declaration} | throwError \"Missing source module\"\n"
                         f"  unless env.header.moduleNames[idx]! == `{entry['module']} do\n"
                         f"    throwError \"Theorem declared in a different module\"\n"
                         f"#check {declaration}\n#print axioms {declaration}\n")
    # Lean prints this message after collecting every transitive axiom.
    marker = re.search(r"(?m)^'" + re.escape(declaration) +
                       r"' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)\.?$",
                       output, flags=re.DOTALL)
    if marker is None:
        raise RuntimeError(f"Unable to interpret Lean axiom audit for {declaration}:\n{output}")
    axioms = sorted(value.strip() for value in (marker.group(1) or "").split(",") if value.strip())
    disallowed = set(axioms) - allowed
    if disallowed:
        raise RuntimeError(f"{declaration} depends on unapproved axioms: {', '.join(sorted(disallowed))}")
    statement = output[:marker.start()].strip()
    if not statement:
        raise RuntimeError(f"Lean did not return a type for {declaration}")
    return {**entry, "axioms": axioms, "lean_statement": statement,
            "audit_status": "passed"}


def audit_project(allowed):
    modules = ["Astra"] + [".".join(path.relative_to(ROOT).with_suffix("").parts)
                           for path in sorted((ROOT / "Astra").rglob("*.lean"))]
    if any(not NAME.fullmatch(name) for name in modules + sorted(allowed)):
        raise ValueError("Invalid Lean module or axiom name")
    imports = "\n".join(f"import {module}" for module in modules)
    module_names = ", ".join(f"`{name}" for name in modules)
    axiom_names = ", ".join(f"`{name}" for name in sorted(allowed))
    source = f"""{imports}
import Lean
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let modules := #[{module_names}]
  let allowed := #[{axiom_names}]
  let mut checked : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless modules.contains env.header.moduleNames[idx]! do continue
    match info with
    | .thmInfo _ | .axiomInfo _ =>
      checked := checked + 1
      let axioms ← Lean.collectAxioms name
      for dependency in axioms do
        unless allowed.contains dependency do
          throwError m!"{{name}} depends on unapproved axiom {{dependency}}"
    | _ => pure ()
  logInfo m!"Audited {{checked}} project theorems and axioms"
"""
    print(lean_output(source).strip())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--registry-only", action="store_true", help="Validate metadata without running Lean")
    args = parser.parse_args()
    entries = load_registry()
    if args.registry_only:
        print(f"Validated {len(entries)} registry entries")
        return
    build_dir = ROOT / ".research-build"
    build_dir.mkdir(exist_ok=True)
    report = build_dir / "theorems.json"
    report.unlink(missing_ok=True)
    subprocess.run(["lake", "build"], cwd=ROOT, check=True)
    allowed = set(json.loads((ROOT / "research/axiom-policy.json").read_text())["allowed"])
    if "sorryAx" in allowed:
        raise ValueError("sorryAx must never be permitted")
    audit_project(allowed)
    audited = [audit(entry, allowed) if entry["status"] == "verified" else entry for entry in entries]
    report.write_text(json.dumps({"theorems": audited}, indent=2, ensure_ascii=False) + "\n")
    print(f"Audited {sum(entry['status'] == 'verified' for entry in entries)} verified declarations")


if __name__ == "__main__":
    main()
