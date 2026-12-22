# V88 · Scope of the grid estimate

[Statement](quadgrid.md) · [Proof](quadgridproof.md) · [Interpretation and controls](quadgridratio.md)

## 1 · What is imported

The starting point is the [finite three-letter test](tolerance.md). The [source map](tolerancechecks.md) distinguishes the high-letter regrouping in the Alpöge–anonymous–Claude development from the real-error and norm calculations in the OpenAI approach. The new estimate combines those steps with the [local addition tree](deepproof.md). The dichotomy relative to (Err) uses those preceding hand proofs and [the unit-row estimate](unitrow.md). The further interpretation of (Err) uses [the lower comparison](lowerchecks.md) with its named arithmetic input.

## 2 · Formal steps

Under `V88.GridPrice` in the [separate joint track](lean/README.md) the following results have explicit hypotheses.

| Files | Content |
|---|---|
| [QuadGroups](lean/V88/QuadGroups.lean), [QuadCombine](lean/V88/QuadCombine.lean), [QuadTree](lean/V88/QuadTree.lean) | Two integer counts, exact convolution and recombination with arbitrary different leaf data |
| [QuadCost](lean/V88/QuadCost.lean), [QuadRoot](lean/V88/QuadRoot.lean) | Affine estimates through every split, with the two multiplier signs and a nonzero condition on charged sums |
| [QuadLeaf](lean/V88/QuadLeaf.lean), [QuadAll](lean/V88/QuadAll.lean) | From each nonzero leaf's exponential price bound by its mass to (26), under the indicated cost law |
| [QuadFee](lean/V88/QuadFee.lean), [QuadEdge](lean/V88/QuadEdge.lean) | The fee and external charge, including `complete` |
| [QuadLength](lean/V88/QuadLength.lean), [QuadScale](lean/V88/QuadScale.lean), [QuadPaid](lean/V88/QuadPaid.lean), [QuadWindow](lean/V88/QuadWindow.lean) | Uniform parameter choices with projection loss and a height threshold |
| [QuadDetect](lean/V88/QuadDetect.lean), [QuadInvisible](lean/V88/QuadInvisible.lean) | The short-row conclusion from the displayed `supply` hypotheses. `invisible` chooses constants before the height, alphabet, field and candidate-specific data. |

The geometry giving the leaf estimate and cost law, the specialization to the full routed square including boundary and denominator bookkeeping, and the equivalences of arithmetic statements remain hand proofs. The earlier finite circuit estimates are in [FirstTwo](lean/V88/FirstTwo.lean) and its imports. No end-to-end formal implication from failure of an arithmetic axiom is being claimed.

## 3 · Controls and handoff

Run `python3 -B diagnostics/quadgrid88.py --large`. The test compares binary convolution against full three-letter expansion on 195 exact integer-scaled examples, with 6,240 cutoff pairs. It finds 678 cases of fractional intermediate classes in a group that becomes integral when summed, tests 101 tree fees and checks 12,000 choices of scale including both endpoints. These 19,214 checks use integers. They do not sample geometric prices or decide (Err).

In review, check (25) before applying the boundary wires, and that the same signed permutations work throughout. In (27) the leaf length may grow at the lower end of the height interval. The constants stay fixed. Next ask what a positive reading ratio forces about ranks under local linear operations with small coefficients. A substantial family of such forced equalities could rule out a proposed counterexample without estimating the price directly.
