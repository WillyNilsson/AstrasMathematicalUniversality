# V88 · Checks and handoff for quadratic precision

[Statement](deep.md) · [Construction](deepproof.md) · [Endpoint](deepvalue.md) · [Replay](lean/README.md)

## 1 · What is in Lean

[TileDeep](lean/V88/TileDeep.lean), theorem `V88.Tile.deepen`, produces **one and the same** array over a commutative ring satisfying the ideal congruence, geometric cost bound and coefficient bound at every absolute value. It assumes the explicit block cost rules of [TileValue](lean/V88/TileValue.lean), the estimates for the seed and error, and the estimate for attaching the boundary. The log alphabet $u$, width factor $w$ (set to $\log2$ in the proof), radius and loss parameters are real inputs with the inequalities displayed there. The conclusion is before the final restriction to a binary subalphabet.

| Modules | What is checked |
|---|---|
| [TilePoly](lean/V88/TilePoly.lean), [TileIdeal](lean/V88/TileIdeal.lean) | Evaluation at one, degree and convolution laws, membership of each coefficient and of the truncated error in the requisite powers of any ideal. |
| [TileBudget](lean/V88/TileBudget.lean), [TileValue](lean/V88/TileValue.lean), [TileCut](lean/V88/TileCut.lean) | The exact binary-tree recurrence, cost of each coefficient and simultaneous truncation with the $52$ bound. |
| [TileFrame](lean/V88/TileFrame.lean), [TileBoard](lean/V88/TileBoard.lean) | The actual sum over interior assignments, preservation of a pair of equality wires, number of strands and outer congruence. |
| [TileEdge](lean/V88/TileEdge.lean), [TileLoss](lean/V88/TileLoss.lean) | Sum of connector lengths using the squared offsets, deduction of (80), the choice of $g$ and degree threshold. |
| [TileHouse](lean/V88/TileHouse.lean), [TileMass](lean/V88/TileMass.lean) | Absolute-value majorization before truncation, $2m(m-1)$ interior labels and the simultaneous coefficient bound. |
| [TileSize](lean/V88/TileSize.lean) | All-size dyadic covering with bounded repetition and the scalar quadratic precision estimate. |

Applying these hypotheses to the specific geometric functional, passing to all binary sizes including the projection, the field norm lower bound, and the zero-rate formula (82) remain hand arguments. No assertion that the hypotheses of (76) hold for an actual defective example is made.

## 2 · Additional exact controls

[Program](../../diagnostics/deep88.py). Run `python3 -B diagnostics/deep88.py` for 13,039 checks or append `--all-pairs` for 148,348. Integer arrays and rational scalars, seed 880255. The larger run compares column and row sweeps 110 times, with 1,280 exterior coefficients on the two-by-two grid also checked by enumerating every internal letter assignment and every subset of error positions. In total there are 8,960 exterior entries and 136,960 truncations on two-by-two and four-by-four grids at primes 2, 3, 5, 7 and 11. The 1,037 scalar checks use **hypothetical** initial losses and exact rational optimizers through side $2^{60}$. In the negative control the degree-zero truncation of the square with tile $4D(2)$ is $4^4D(4)$, correct modulo 3 and wrong modulo 9. The degree bound cannot simply be raised by one.

## 3 · Handoff

Check that the cost of the degree-$a$ sum is paid at the enclosing rectangle before contracting, that the boundary orientations in `Frame.step` agree with the alternating geometric joins, and that no arithmetic property enters (78). The next issue for the foundational comparison is how to obtain a normalized choice from a collection satisfying an arithmetic budget while retaining joint restrictions. The height bound opens a second route through restricted tests on integral arrays.
