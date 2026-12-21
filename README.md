# Grouped ranks on powers of a complete graph

This independent build checks the grouped rank inequality in Theorem 1 of *Grouped ranks and sparse determinantal varieties on powers of a complete graph*. The ten V88 modules come unchanged from the [Astra research checkpoint](https://github.com/WillyNilsson/AstrasMathematicalUniversality/tree/e2295080ca92bd968ced301a2fffe84c3080e361/research/v88/lean/V88). This branch is a standalone proof archive. It does not modify the exploration branch.

The main theorem is V88.Slab.rank_sum in V88/RankSum.lean. Its hypotheses allow arbitrary fields and repeated or missing labels. The written proof uses a degenerate bilinear pairing. Lean uses subspaces and annihilators in a common space. The equality example, parameter count and tensor consequences are separate written arguments.

Run the following with elan, git, and the pinned Lean and Mathlib versions.

~~~sh
lake exe cache get Mathlib.LinearAlgebra.FiniteDimensional.Lemmas Mathlib.LinearAlgebra.Dimension.Constructions Mathlib.LinearAlgebra.Matrix.Rank Mathlib.Tactic.Linarith Mathlib.Tactic.Ring
lake build
lake env lean Audit.lean
lake env leanchecker --fresh V88
~~~

Willy Nilsson directed the research. ChatGPT and Codex developed the mathematical and formal arguments.
