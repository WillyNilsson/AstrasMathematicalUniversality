# V87 · Diagnostics and failure cases

The [main note](../findings-087.md) distinguishes the mathematical claims. These experiments test finite instances and challenge the conventions used in the arguments. Most of the cases are related by construction. The counts measure work performed and give no statistical confidence level.

## Reproduce

From the repository root, use Python 3.10+ and the standard library. The ten scripts stop on failed comparisons. Keep [line87.py](../../diagnostics/line87.py) and the other scripts together.

```sh
python3 -B diagnostics/check87.py --all-pairs
python3 -B diagnostics/derivative87.py
python3 -B diagnostics/geometry87.py --all-pairs
python3 -B diagnostics/sampling87.py --all-pairs
python3 -B diagnostics/planar87.py --all-pairs
python3 -B diagnostics/transfer87.py --all-pairs
python3 -B diagnostics/regions87.py --all-pairs
python3 -B diagnostics/visibility87.py --all-pairs
python3 -B diagnostics/seam87.py --all-pairs
python3 -B diagnostics/curvature87.py --all-pairs
```

Remove each `--all-pairs` for the quick suite. The quick versions also run in `python3 scripts/numerics.py` with the earlier diagnostics. The switch enlarges specific finite ranges. Other tests, including the seeded draws, remain samples.

| Script | Registered check | Quick cases | Extended cases | Seeds |
|---|---|---:|---:|---|
| [check87](../../diagnostics/check87.py) | NUM-LINE-087 | 15,193 | 127,427 | 87, 8701, 8702 |
| [derivative87](../../diagnostics/derivative87.py) | NUM-DERIVATIVE-087 | 4,386 | 4,386 | 87041 through 87044 |
| [geometry87](../../diagnostics/geometry87.py) | NUM-GEOMETRY-087 | 21,383 | 452,929 | 87061 |
| [sampling87](../../diagnostics/sampling87.py) | NUM-SAMPLE-087 | 7,906 | 101,007 | 87057, 87058 |
| [planar87](../../diagnostics/planar87.py) | NUM-PLANAR-087 | 20,144 | 78,451 | None |
| [transfer87](../../diagnostics/transfer87.py) | NUM-TRANSFER-087 | 1,590 | 1,790 | None |
| [regions87](../../diagnostics/regions87.py) | NUM-REGIONS-087 | 1,365 | 8,144 | None |
| [visibility87](../../diagnostics/visibility87.py) | NUM-VISIBILITY-087 | 4,269 | 45,175 | None |
| [seam87](../../diagnostics/seam87.py) | NUM-SEAM-087 | 77,668 | 2,787,489 | None |
| [curvature87](../../diagnostics/curvature87.py) | NUM-CURVATURE-087 | 1,520 | 23,175 | None |
| Total | | **155,424** | **3,629,973** | |

Both runs passed. They overlap. Do not add the two totals. Computations use integers and fractions, including power comparisons to eliminate logarithms in the sampling checks. The floating point comparisons use absolute tolerance $10^{-10}$ in `geometry87.py` and `planar87.py`, $10^{-8}$ in `transfer87.py` and $10^{-9}$ in `regions87.py`. The angular calculation in `planar87.py` discards intervals of length below $10^{-14}$ and uses the same tolerance for hull orientation. The quadrature and hull in `transfer87.py` use $10^{-12}$, elimination skips pivots below $10^{-11}$ and directional increments below $10^{-13}$ are ignored. The inverse tests in `visibility87.py` use $10^{-9}$, tightened to $10^{-10}$ for additive subset checks. The parabola calculation uses 96 decimal digits with an absolute allowance of $10^{-82}$ on the gap comparison. No proof depends on the numerical tolerance.

## What could have gone wrong?

* **Small shifts of probability.** [The V86 comparison](curvature.md) checks finite entropy differences with 80 decimal digits and absolute tolerance $10^{-60}$. Projections, the incompatible fits, weighted pair counts and pairwise independence tests use exact rational or integer arithmetic. The extended run counts 3,134 score checks, 3,882 checks on specific families and 16,159 checks of enumeration totals and accepted families. The number of eligible families in §5 of that note is the size of the space covered by matching partial sums. We do not count each of those families as a separate test.
* **Joining copies.** [The local table test](seam.md) finds 3, 10, 35 and 116 successes per pair of fixed outer strings at lengths one through four. In the extended run we checked all 1,727,604 input pairs of the proposed tables, and 24,192 in the permutation group examples. The enumeration checks 35,537 down-sets and 25,261 splits of the list budgets. A separate search on 971,808 uncompressed subsets containing zero reaches the same optima through length three. Two integer entropy comparisons and a subdivision visiting 3,085 triangles certify the bounds on the exponential rate. No tolerance enters the certificate. These counts refer to the local operation, not to independent measurements of a tensor price.
* **Visibility and choice of representation.** The tests in [visibility.md](visibility.md) check all zero or one weights on nonempty cuts for up to three reports, plus 1,046 examples where parity hides a joint dependence. A first implementation of the alternating sum omitted some subsets by overwriting its input mask. The two-report case caught this and the final runs enumerate submasks of the fixed input. All 32,767 successive width gaps on 15 parabola sites have the predicted sign and satisfy the bound. The minimum observed was approximately $2.06\times10^{-38}$. For [the placement estimates](placement.md), we checked 4,092 regular polygon subsets, 1,672 irregular corners and all 2,048 masks of an eleven-report binary construction.
* **Finite intersections.** In [the finite proof](finite.md) the cost is a difference of two widths. We constructed the intersections by exact rational edge crossings and compared 6,928 such differences against a separate angular integration, including collinear cases. We also recovered all subset widths for the norm $|x+2y|+2|y-x|$ by exact arithmetic. The proposed minimum improved on taking the sum of all pair segments in 192 of 216 configurations. In all 211 nontrivial cases, shrinking the shape by half broke at least one pair test. We checked 789 balanced relations, including every such support on a four-by-four grid. These are geometry and counting tests. The two-report Lean comparison uses the actual tensor price APIs.
* **Calibration and ordering.** For the auxiliary norm $|x|+2|y|$ we reduced the rotation weights by affine dependence and checked all cuts and widths. The example of separate maximizers incurs a gap of about 0.00732458. A nonassociative table with 30 elements passes 900 endpoint permutations and 600 prefix steps. All eight binary digits fail on the six pairs. The 189 directional checks compare the bounds (4) and (5) in [the limiting argument](spread.md) at adjacent depths against the cut sum. They do not measure an unknown tensor value. [The finite proof](finite.md) subsequently removed the need to extrapolate from those bounds.
* **Deletion.** Tests cover [the parity example](polygon.md), full and restricted values, and 43,904 binary maps with affine restrictions. Of 27,000 instances testing [the individual information criterion](cuts.md), 7,248 passed the criterion and 19,752 supplied obstructions. All expected outcomes were checked, including the negative controls.
* **One bit.** The [four-outcome example](rounding.md) exhausts all 16 ordered two-slot devices, including repeats. The exponentiated double gap is exactly 4. In natural units the loss is $\log 2>3\log(5/4)$, exceeding the sum of three sharp independent grid allowances. All six distinct pairs give the same conditional sum. Each outcome is in three pairs. This also checks the proposed mixing law.
* **Delayed failure.** For $s=2,3,4,5$ the extended run checks all square minors containing the row of ones in the odd-cycle examples with $2s$ outcomes. Each proper minor has magnitude at most one. The full determinant has magnitude two. At each of $s,s+1,s+2$ slots it checks a fractional solution against every integral occupancy vector. The reported 99,323 cases for this group include these minors, occupancy tests and the preceding parity example. The claim for all $s$ requires the [hand argument](rounding.md).
* **Other laws.** The remaining 1,684 sampling cases compare finite grid optima, the two expressions for the information gap, changes of coefficient arrangement and flow rounding. The [Lean identity](lean/V87/Leakage.lean) treats arbitrary real rewards on outcomes. The flow application in [sampling.md](sampling.md) distinguishes rewards that depend only on transitions.
* **What a measurement misses.** The extended geometry run includes 28,896 five-dimensional flag cases and 176 six-dimensional profiles. It also checks 347,270 encodings by rectangles and 67,328 translation cases. In 608 cases constant shifts change the observed partition, even though the scalar change vanishes. See [the probe example](matrices.md) and [the operation hypotheses](arena.md).
* **Order and index controls.** In 4,800 relative flag cases, deliberately using the wrong order fails 23 times. Omitting the clearing index fails 96 of 265 Gram matrix cases. In the first-order tests, incorrect tie order fails 1,039 of 2,457 cases. The wrong direction of comparison fails 8 of 400 filtrations. Reversing the triangular order fails 33 of 36 cases and 23 of 36 cases in the variant allowing zero masses. These failures are expected and concern variants of the statements. See [the global estimate](global.md) and [the first-order note](firstorder.md).
* **Size of one case.** For the 109,561 binary tensor-product pairs, one reported case includes all 67 subspaces of the four-dimensional binary input. Other cases may check a single determinant. These units have no common weight.

## Proof checks

For the existing Astra project run `python3 scripts/verify.py` and `lake env leanchecker -v Astra`. On this round the project audit covered 241 project theorems and axioms and 12 previously verified registry declarations. The numerical runner passed 43 diagnostics, including all ten above. The existing project's audit does **not** load the comparison modules.

For the comparison itself use [the separate Lean runner and dependency trace](lean/README.md). It documents versions, input hashes, compatibility changes in four imported files, axiom checks, the kernel replay procedure and its limits. See [the source map](sources.md) for what the public reports establish independently of these checks.
