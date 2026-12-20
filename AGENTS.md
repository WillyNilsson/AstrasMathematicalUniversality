# Research integrity

- Use Lean and Mathlib as the source of truth for formal verification. Compile every change and run `python3 scripts/verify.py` before stating a theorem is verified.
- Register significant conjectures and results with stable IDs in `research/theorems.json`. Preserve the distinction between `conjectured`, `partial`, and `verified`.
- Do not use `sorry`, `admit`, fabricated axioms, disabled proof checks, or unapproved native-computation axioms to mark a result verified. Keep genuinely incomplete work in the registry or research notes.
- Record exact assumptions and limitations. Do not silently strengthen theorem statements or claim priority or novelty without literature review.
- Make numerical research reproducible: deterministic inputs, explicit tolerances, meaningful failure conditions, and case counts. Treat numerical evidence as separate from proof.
- Use real bibliographic metadata from the literature monitor or primary publications. Confirm cited papers support the claims they accompany.
- Run `lake env leanchecker Astra` for routine kernel replay, use `lake check --paranoid` in the clean-source workflow for independent verification, and retain dependency pins. Do not edit generated audit artifacts to promote a claim.
