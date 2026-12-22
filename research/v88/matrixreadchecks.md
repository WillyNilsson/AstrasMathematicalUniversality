# V88 · Rank comparison handoff

[Statement](matrixread.md) · [Weighted determinant bound](matrixvolume.md) · [Asymptotic example](matrixsharp.md)

## 1 · Formal coverage

In `V88.ReadRank` in the [separate joint track](lean/README.md) the two ranks are Mathlib matrix ranks over $\mathbb Q$ after the entrywise inclusion from $\mathbb Z$.

| Files | Content |
|---|---|
| [ReadBasis](lean/V88/ReadBasis.lean), [ReadCount](lean/V88/ReadCount.lean) | Selection of columns and rows, counting distinguishable integer inputs |
| [ReadForms](lean/V88/ReadForms.lean), [ReadTest](lean/V88/ReadTest.lean) | Pullback of a row and (29) for all finite dimensions, including rank zero |
| [ReadRate](lean/V88/ReadRate.lean), [ReadWitness](lean/V88/ReadWitness.lean), [ReadEquiv](lean/V88/ReadEquiv.lean) | Bit bounds, explicit existence of a separating row in the failed test and the scalar converse |
| [ReadExp](lean/V88/ReadExp.lean), [ReadBound](lean/V88/ReadBound.lean) | The exponential comparison (30) with rounding |
| [ReadSquare](lean/V88/ReadSquare.lean), [ReadInterval](lean/V88/ReadInterval.lean), [ReadProduct](lean/V88/ReadProduct.lean) | Injection on both boxes and the two-sided mass bound for a given outer product of integral vectors |

The last step gives $(b+1)^{2(r-1)}\le\sum_{ij}|M_{ij}|$ for that input. One may use the primitive matrix by hand after dividing out the common factor. The general lattice-volume argument, the geometric implications and the sharpness calculation are hand proofs. They use the earlier [grid](quadgridchecks.md) and [reading](unitrowchecks.md) results for the application. No novelty or universal lower-bound claim is intended.

## 2 · Diagnostics

Run `python3 -B diagnostics/matrixread88.py --large`. This checks 1,525 matrices with two boxes, of which 1,290 have nontrivial content and 102 have two injective actions at deficient rank. It also checks 900 bounded integer linear tests and 15 rank-one radix cases. Counts overlap. The weighted minor bound uses all minors of the actual rank and both distinct image counts. Computations use integers.

## 3 · Handoff

For (32) verify the two independent quotient lattice indices and (33). For (34) the maximal minor is selected on $D$ and its rank can fall further on $U$. A large dimension alone cannot compensate for a small coefficient budget. It remains to check whether the same underpriced array can also pass nonlinear tests of controlled degree. The product of different arrays is easier, since each factor can be chosen after the height of its predecessors is known.
