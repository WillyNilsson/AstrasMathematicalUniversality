# V88 · Agreement on codes, proof boundary and review

[Statement](codeagreement.md) · [Grid with an arbitrary spectator](codeproduct.md) · [Selection and field ascent](codechoice.md)

## 1 · What is in Lean

The separate [V88 build](lean/README.md) contains the following steps.

* [PlaceBalance](lean/V88/PlaceBalance.lean) isolates a single infinite place from the global weighted inequality, combines both uses of the exterior norm and takes the two error tolerances in their specified order.
* [CommonMask](lean/V88/CommonMask.lean) gives one simultaneous mask from the per-input second moments. [PortRMS](lean/V88/PortRMS.lean) handles sign cancellation when the connected symbols distinguish assignments.
* [Upgrade](lean/V88/Upgrade.lean) proves simultaneous attainment from the mixed bound on a compact family of additive evaluations closed under common mixing. It uses [the threshold equivalence](lean/V88/Saturation.lean) with the monoid of pairs.
* [LiftCaps](lean/V88/LiftCaps.lean) combines the normalized weighted estimate with that compact argument. The hypotheses include the finite grid inequalities with arbitrary small boundary and decomposition errors, pointwise attainment of the envelope and the individual caps on the distinguished monoid.

In the last implication the monoid of codes can be the free monoid of **unsigned** tests. The proof of the additional inequality in expectation for arbitrary phases uses the same compact argument without concluding equality from a missing cap. The realization of the grid, residue, envelope, completion, field extension and support statements remains a hand argument.

## 2 · Exact tests

Run `python3 -B diagnostics/caps88.py --all-pairs`. The [script](../../diagnostics/caps88.py) uses integers only. It reports 20,443 checks. The routine diagnostic uses a smaller selection.

| Cases | What is tested |
|---:|---|
| 9,408 masks and 7 families | Enumerate all digit shifts and signs for seven small checks with internal and sometimes external symbols. Include an input aligned with the check and four arrays with real and imaginary parts depending jointly on the connected symbols and spectator coordinate. Test the mean squared output and the existence of one common mask. |
| 9,945 and 81 | Cleared inequalities for three place weights and the equality examples for the one-place bound. The factor $1/n_z$ is sharp for this scalar argument. |
| 1,000 | All nonnegative integer weights below ten on three tests in the selection example below. |
| 2 | Worst case versus average and the cost of using a single mask on two inputs. |

The $\mathbb Z/4\times\mathbb Z/4$ case has 3,968 acceptable masks among 4,096. Thus the aligned input can invalidate a choice. On the diagonal check $U\mapsto U_{00}+U_{11}$, the squared operator norm is $2$ while the average squared gain of the signed, shifted check is $1/2$. For the two inputs $(1,1)$ and $(1,-1)$ a signed two-letter sum gives energy $4$ on one and $0$ on the other. The expectation is $2$ each. In general the simultaneous guarantee cannot simply keep the one-input mean bound.

For an abstract selection control, suppose the available vectors of values are $(2,2,0),(4,0,1),(0,4,1)$. The first two coordinates must stay at least $2$ and the third must reach its cap $1$. Every nonnegative linear test of $(2,2,1)$ is passed by some vector, but none passes all three requirements. The equal mixture of the last two passes them together. These vectors illustrate the compact argument only. They are not claimed to be realizable tensor prices.

## 3 · Handoff

Check that the code contractions never see the spectator indices. Keep the old comparison for every boundary, including the mask chosen after reading the short decomposition. The masks may vary with the place in the **separate bound on an envelope**. Within the selected law the tests must all hold simultaneously. The large grid limit is after the power limit, since otherwise the exterior width may multiply an uncontrolled logarithm of the number of terms.

Two next questions are whether the original infinite samples already have the exact code value without any maximality assumption, and whether a reversible change of coordinates can turn families of tensors with nontrivial phases into these codes. The theorem does not answer the first question.
