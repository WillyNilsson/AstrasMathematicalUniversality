# V88 · Verification of the fixed-size rank criterion

[Statement](fourtest.md) · [Proof](fourproof.md) · [Exact environment](lean/README.md)

## 1 · What is mechanized?

The V88 comparison build uses the two pinned source trees and Lean 4.36. It is separate from the main Astra audit. In [FourTest](lean/V88/FourTest.lean), `Test q` uses actual integer determinants and field ranks of reductions of the same array. There is no oracle for the predicted rank or the radical in `Test`. Only primes dividing the integer determinant are enumerated.

| Lean files in order of argument | Responsibility |
|---|---|
| [OneArray](lean/V88/OneArray.lean), [SignedFour](lean/V88/SignedFour.lean) | Six entries, three groupings, change of basis and preservation of ranks over fields and determinants over integers. |
| [SmithFour](lean/V88/SmithFour.lean), [SixLoss](lean/V88/SixLoss.lean) | Prime sums and inequalities including the possible overlap at 2. |
| [RadLog](lean/V88/RadLog.lean), [SixDivisor](lean/V88/SixDivisor.lean), [SixHeight](lean/V88/SixHeight.lean) | The degree-six identity, content and height bounds, and the second application of a postulated rational inequality. |
| [SixWide](lean/V88/SixWide.lean), [SixSlope](lean/V88/SixSlope.lean) | The degree-two change of triple, every input including the equal pair, and both directions with the limiting slope. |
| [SixEndpoint](lean/V88/SixEndpoint.lean), [SixCriterion](lean/V88/SixCriterion.lean) | Failure at equality, exact conversion of quantifiers and normalization of the coefficient. |
| [FourTest](lean/V88/FourTest.lean), [SharedAbc](lean/V88/SharedAbc.lean) | Actual ranks at all relevant primes and equivalence in the two source conventions. |
| [Source88](lean/Source88.lean) | Separate `--roots` application to the imported AAC proof. |

The most direct review targets are `V88.SixPoint.fixed_size`, `V88.SixPoint.openai_fixed` and `V88.SixPoint.test_fails`. The latter does not take a proof of abc as input. `V88.FromAAC.threshold` and `V88.FromAAC.openai_via_cuts` are applications. They have a separate axiom audit and kernel replay.

The [OpenAI definition file][basic] is compiled unmodified, with its source digest in [books.py](lean/books.py). The actual [OpenAI reduction][reduction] invokes a finite obstruction to obtain the rational conjecture. That proof is outside this comparison build. Importing the **statement** is sufficient for the two-way identification. The separate application imports the [AAC theorem][aac] from its pinned project. This tests that the statement actually supplied by that source suffices. It does not assert a second independent Lean proof of the bound inside V88.

The connection between the stated binary array and the general exterior powers, the interpretation of these measurements as limits of the two prices and the literature comparison are hand arguments. No claims of priority or proof identity are made.

## 2 · Additional independent checks

Run `python3 -B diagnostics/fourtest88.py` for 7,317 checks. Add `--all-pairs` for 124,428. [Source](../../diagnostics/fourtest88.py). All assertions use exact integers.

* Use every coprime $0<a<b$ with $a+b\le48$ or 192 respectively. Reconstruct tensors by the signed color determinants of [the original computation](../../diagnostics/marked88.py). Verify the three frames, determinant, and modular ranks by ordinary elimination at every prime of each determinant, also including $2,3,5,7$ whether or not they divide it.
* Check the exact radical overlap. For these triples, among the three within-cut pairs $(M,S)$ only one can have a common prime, namely 2 where $M$ is even. Between secondary factors the only possible common prime is 3, occurring in all three exactly when $3\mid(b-a)$. These stronger sample checks are separate from the weaker overlapping-factor bounds used in Lean.
* Test (3) of [the proof](fourproof.md) and its normalized height and prime support. When $2(b-a)\le c$ check the second cover including its ratio requirement. The longer run covers 5,614 triples, 93,535 prime-rank comparisons and 2,809 uses of the second cover. Check the power-of-three boundary family up to $n=9$ or 14 respectively.

## 3 · Handoff

For an independent review, start at the actual array and `Test` rather than the diagonal model. Confirm the ordering of the bits and sign on the third cut, the use of the determinant's own prime support, and the inequality directions when replacing the coefficient by its reciprocal. Then check that the non-split case in the reverse direction incurs the factor two on the error only. The next question is how to recover the sharp factor at other fixed sizes and on genuine mixtures from the same marked-line comparison.

[basic]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC/Basic.lean
[reduction]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ABC/Rational/Reduction.lean#L22-L32
[aac]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/Abc.lean#L18-L34
