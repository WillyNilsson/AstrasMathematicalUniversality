# Diagonal tests · formal scope and handoff

[Statement](volume.md) · [Determinants](volumeproof.md) · [Packing](volumepack.md) · [Joint track](lean/README.md)

## 1 · Lean 4.36

| Modules | Checked result |
|---|---|
| [VolumePivot](lean/V88/VolumePivot.lean), [VolumeHadamard](lean/V88/VolumeHadamard.lean) | Removing components of other rows preserves the determinant. The resulting product estimate implies Hadamard's inequality. |
| [VolumeMixed](lean/V88/VolumeMixed.lean), [VolumeLower](lean/V88/VolumeLower.lean) | A nonzero mixed determinant selects at most the rank of the large part. `V88.Volume.cost` gives the finite exponent inequality using nonsingularity over the integers. |
| [VolumeMod](lean/V88/VolumeMod.lean), [VolumeWords](lean/V88/VolumeWords.lean) | The scalar after integer multiplication may be even. It must survive the modulus. The inverse calculation is checked on words of every length. |
| [VolumeDiagonal](lean/V88/VolumeDiagonal.lean), [VolumeDistance](lean/V88/VolumeDistance.lean), [VolumeLabels](lean/V88/VolumeLabels.lean) | `V88.Volume.diagonal_labels` and `distance_labels` give (1) directly on the two-index readings with products of two local bounds on each side. Both high and low errors enter. |
| [PackDigits](lean/V88/PackDigits.lean), [PackRead](lean/V88/PackRead.lean), [PackHeight](lean/V88/PackHeight.lean), [PackTable](lean/V88/PackTable.lean), [PackImage](lean/V88/PackImage.lean) | `V88.Pack.image` gives the construction for arbitrary bounded pair multipliers on all entries, with the height, the count constraint and both errors. |

Translating the selected readings from the original four sites, choosing the subcubes and the multiplier tables, and comparing constants and rates are by hand. The finite theorem on words is a real coefficient estimate. Only the upper bound needs the actual dyadic class. The [preceding height note](short.md) now uses the absolute value and reduced denominator wording of [Eto v2, §4.2](https://hexagonmath.org/pdf/2612.04265v2#page=15). Its proof already used precisely these two bounds.

## 2 · Reproducible checks

Run `python3 -B diagnostics/volume88.py` for 63,590 checks or `python3 -B diagnostics/volume88.py --large` for 954,690. The [script](../../diagnostics/volume88.py) uses integers, exact rational errors, fraction-free elimination and seed 880271. The expanded run covers 36,805 local heights, 38,476 multiplier entries, 24,408 coefficient entries, 838,800 four-site pair entries and 210 determinants. It separately counts 15,991 occurrences with **both** errors nonzero. These are counts of checks or events, including overlapping ones.

## 3 · Handoff

Compare the hypothesis order and the determinant argument in [Eto Appendix B.1(c)](https://hexagonmath.org/pdf/2612.04265v2#page=50) with the fixed-format question in [Remark C.16](https://hexagonmath.org/pdf/2612.04265v2#page=62). Check that in the first lower bound the clearing factor depends on a row only after multiplying by the input coefficient. In the second one division by the distance power leaves a strict factor of two. In both, independent permutations could invalidate the common low-rank multiplier. Next test which part survives mixing, and which of these obstructions can actually distinguish geometric and arithmetic comparison.
