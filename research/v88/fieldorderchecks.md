# V88 · Checks for the ordered extension criterion

[Statement](fieldorder.md) · [Proof](fieldorderproof.md) · [Compact choice lemma](fieldchoice.md)

## 1 · A boundary to the conclusion

Consider the abstract semiring of polynomials in $x,y$ with nonnegative integer coefficients, with simultaneous interchange of the two variables. Read a nonzero polynomial by the logarithm of its evaluation. The upper orbit is evaluation at $(2,8)$ or $(8,2)$. The lower orbit is evaluation at $(4,4)$.

On **every invariant polynomial** the upper value dominates the lower one. Indeed
$$
 2\cdot4^{i+j}\le2^i 8^j+8^i 2^j
$$
by the arithmetic and geometric means. Sum over the monomials with their nonnegative coefficients and use symmetry. But at $x$ or $y$ each upper extension fails against the lower one. Here the analogue of $A_X$ for $X=x$ is $2xy$ of common reading $\log32$, and that of $B_X$ is $x+y$ of readings $\log10,\log8$. Thus (17) fails. The best factor is 2. Necessity follows at the cheaper variable. Sufficiency follows term by term and $\sum c_i v_i^2\le(\sum c_i v_i)^2$ for integer $c_i\ge0$.

This is a control for the formal order argument. It does not construct an incompatible pair of tensor flats. A proof that (17) is automatic for those flats would need additional input.

## 2 · Formal and computational scope

In namespace `V88.LiftOrder` the [separate Lean track](lean/README.md) includes the following results.

| Files | Content |
|---|---|
| [LiftFuse](lean/V88/LiftFuse.lean), [LiftCompact](lean/V88/LiftCompact.lean) | Combining two violations and the full compact theorem `below` under its explicit hypotheses |
| [LiftMean](lean/V88/LiftMean.lean), [LiftCharge](lean/V88/LiftCharge.lean) | Jensen's inequality for the factor, permutation invariance and bounds by the minimum |
| [LiftTrace](lean/V88/LiftTrace.lean), [LiftCriterion](lean/V88/LiftCriterion.lean) | The logarithmic difference and `criterion` in both directions for abstract group-indexed readings with the action, power and combination rules |
| [LiftPeak](lean/V88/LiftPeak.lean), [LiftControl](lean/V88/LiftControl.lean) | The maximizing-function criterion, invariant polynomial inequality and scalar countermodel |

The field identifications, tensor realizations of the operations, normal-closure statements, optimal factor formula and consequences for law transfer are by hand or use cited inputs. In particular `criterion` takes the two arrays of readings as data. It does not formalize Galois descent of tensor flats.

Run `python3 -B diagnostics/fieldorder88.py` for 703 checks or add `--large` for 12,920. The [exact script](../../diagnostics/fieldorder88.py) exponentiates prices at width one and checks the ratios with fractions. In the larger run 4,267 cyclic examples with no ordered shift get one polynomial defeating all shifts. In 2,450 of these the generators considered separately could use different shifts. Other tests include 4,522 ordered checks and 1,681 monomial pairs in the example above. Counts overlap.

## 3 · Handoff

* Check that the ordinary trace array uses one extra basis coordinate **per site**, even on a powered tensor. Repeating the trace construction per copy changes the cost.
* For (20) apply the construction to $X^n$. The omitted factor is the whole powered tensor. For the direct-sum argument pad to the same support before taking that sum.
* The remaining problem is whether the specific inequalities (17) follow from additional structure of actual tensor geometries. One route is to look for separating equality cases in the trace maximum. Another is to test how a shared estimate on the ground field constrains the gaps on these two tensors.
