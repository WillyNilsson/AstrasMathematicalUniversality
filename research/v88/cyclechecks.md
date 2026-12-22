# V88 · Checks and handoff for the cycle criterion

[Statement](cycle.md) · [Proof](cycleproof.md) · [Examples](cycleexamples.md) · [Replay](lean/README.md)

## 1 · What is checked in Lean

| Module | Scope |
|---|---|
| [CycleSigned](lean/V88/CycleSigned.lean) | Signed integer separation for two compact convex sets of finite profiles, via the earlier integer orthant theorem. |
| [CycleProfiles](lean/V88/CycleProfiles.lean) | Cyclic telescoping, vanishing on nonnegative cycles and the common-profile criterion for a permutation of the families. |
| [CycleSeparate](lean/V88/CycleSeparate.lean) | Negative total of individual upper bounds as in (69), with nonnegative integer observations. |
| [CycleBalance](lean/V88/CycleBalance.lean) | Balancing a negative total with integer offsets at a prescribed unit, even with a fixed error allowance. A nonnegative total cannot be balanced into a strict reversal. |
| [CycleSpan](lean/V88/CycleSpan.lean) | Group of signed normalized differences of an additive observation set and real scaling by approximation. |
| [CycleLattice](lean/V88/CycleLattice.lean) | Positive parts and maxima from the uniform error bound (67). |
| [CycleDensity](lean/V88/CycleDensity.lean) | Uniform density by the lattice form of Stone–Weierstrass. |
| [CycleMeasure](lean/V88/CycleMeasure.lean) | For regular probabilities on compact Hausdorff spaces, equality on the original means implies equality of measures under the observation hypotheses. |
| [CycleTriangle](lean/V88/CycleTriangle.lean) | Three sets with pairwise and no triple intersection. Exact scalar gaps and every strict sign of the example. |

The tensor realizations use [the earlier row theorem](tightchecks.md) and [the stack arguments](recordproof.md). Tensor-to-profile reduction, arithmetic hypotheses, scalar offsets over arbitrary number fields, the infinite set of coordinates, and [the argument for varying rates and geometries](cyclebase.md) remain hand proofs. The theorem about the two families of source data is not being marked as formally verified.

## 2 · Additional numerical controls

Run `python3 -B diagnostics/cycle88.py` for 776 controls or add `--all-pairs` for 9,366. [The program](../../diagnostics/cycle88.py) uses integers and exact fractions, seed 880253. On grids through denominator 34 the larger run checks 2,051 triples of actual matrix score ratios, clearing the denominators of the mixture coefficients before exponentiating. There are 285 edge signs. Another 900 cycles of lengths 2 through 10 give 5,400 separate comparisons after rounding. There are 729 signed tests on the disjoint deterministic sets and one boundary check for a single mean. No solver for the space of normalized prices is assumed.

## 3 · Replay correction

A clean replay exposed an order error in the earlier list for the factorial estimate. `LadderTel` imports `LadderRound`. The latter was present in the incremental build but was listed later in the clean runner. [The runner](lean/replay.py) and audit now put it first and check missing, duplicate and late local modules before building upstream dependencies and again on the snapshot. The check was tested with those three errors introduced in memory. All four dependent ladder modules and the updated audit also passed the targeted replay. No proof, assumption or source pin was changed by the reorder. Keep the clean runner result separate from the targeted replay when reporting progress.

## 4 · Review handoff

The distinction to check is between a supremum of differences and a difference of suprema. Check the choice of a common scalar unit at an observed place, the order in which the infinite-place test products are attached, and the use of (70) **separately at each observed place**. A natural next question is whether a given unpinned arithmetic tuple can be turned into a normalized one by translating positions while keeping additional constraints.
