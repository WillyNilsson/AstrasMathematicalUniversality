# V88 · Checks and handoff for moving the two wires

[Statement](wire.md) · [Proof](wireproof.md) · [Arithmetic consequence](wirelift.md) · [Replay](lean/README.md)

## 1 · Lean boundary

The namespace is `V88.Shift`. Points are pairs of real numbers. A `Cap d s` requires only $s\ge0$, the triangle inequality and the Euclidean upper bound with factor $s$. In particular no hidden translation invariance, symmetry, nonnegativity or differentiability of $d$ is used in the estimate.

| Module | Checked result |
|---|---|
| [WireStrip](lean/V88/WireStrip.lean) | Nonnegative and monotone loss, path inequality and a row of contiguous segments. |
| [WireBend](lean/V88/WireBend.lean) | Quadratic connector error, exact squared offsets, sum of all row bounds. |
| [WireSquare](lean/V88/WireSquare.lean) | (72), lower floor on a grid and existence of one common centre. |
| [WireSlope](lean/V88/WireSlope.lean) | The floor choice of $m$ and the estimate with one rounded cell, including $m=0$. |
| [WireGap](lean/V88/WireGap.lean) | Positive explicit $G_s$, attainment of its coefficient in the slope bound, (71) for a fixed distance, and a translated small loss. |
| [WireCompact](lean/V88/WireCompact.lean) | `sublinear_iff` for a compact space of choices with continuous losses and `Moves`. The latter requires a choice doing at least as well at the origin as any displaced test, separately for each displacement and radius. |
| [WireSmall](lean/V88/WireSmall.lean) | Uniform small-radius test implies (73) without rounding, and the scalar inversion for (75). |

The compact theorem uses the equivalent quantified condition that every positive target relative error is attained at arbitrarily large radii. One finite set of places is treated as one distance after taking expectations. The tensor representation, the final intersection over finite sets of places, the use of crossing rigidity and the translation between valuation rates remain hand arguments.

## 2 · Additional checks

[The diagnostics](../../diagnostics/wire88.py) use exact rational numbers, seed 880254. Run `python3 -B diagnostics/wire88.py` for 725 checks or append `--all-pairs` for 13,981. The larger run checks 11,160 cells, 2,160 strips and 135 complete squares on nonstationary pseudometrics made from clipped scalar projections. There are 360 rational optimizer and rounding tests, including 162 additional checks when the rounded grid is empty, and four collapsed-centre controls. The latter use maximum distance after clipping, which agrees with Euclidean distance after clipping on axis segments. These controls check the estimates and their limitations. They do not sample the space of arithmetic prices.

## 3 · Handoff

Check the large-rate limit in (74) independently, especially the direction of the discard inequality. For an explicit construction try an $m$ by $m$ square of crossing lifts, many parallel copies per cell, and a single truncation on the total number of errors. The critical issue is the width paid when summing different choices of erroneous cells. Group words by counts **within each cell** before paying for a sum on the outside boundary. A separate application would normalize all tuples satisfying a common translation-invariant arithmetic budget without replacing their laws by an average.
