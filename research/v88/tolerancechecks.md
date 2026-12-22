# V88 · Sources, finite checks and handoff for the two-error estimate

[Square](tolerance.md) · [Proof](toleranceproof.md) · [Generalization](tolerancecode.md)

## 1 · What is being combined

The [December readable source][square] of the Alpöge–anonymous–Claude project on zeros states the square lemma uniformly over its admissible flats. See also [the three letters and absolute sum][sum] and [the high-degree regrouping][high]. This is Andrew V. Sutherland's edition with readable names. These are source comparisons, separate from the pinned [Lean 4.36 replay](lean/README.md). [Eto v2 §8.2][err] presents the fixed-flat question. [OpenAI, Arithmetic tensor geometry, §8][atg] controls the real error first and gives a denominator penalty for the other error. Our [earlier fixed-price version](individual.md) uses that order too.

The new calculation here takes the integral sum first, uses a squared norm with paired signs and shifts on the grid, and charges local multinomial counts at a single flat. The finite scalar bound and the change to a sparse test are deductions for review. We have not made an exhaustive search for other forms of these estimates.

## 2 · Lean scope

In namespace `V88.ReverseCut` the following are checked in the [separate track](lean/README.md).

| Files | Scope |
|---|---|
| [FirstHigh](lean/V88/FirstHigh.lean), [FirstTilt](lean/V88/FirstTilt.lean), [FirstSplit](lean/V88/FirstSplit.lean) | Integral regrouping, three-letter masses and both exponential bounds |
| [FirstTest](lean/V88/FirstTest.lean), [FirstPrice](lean/V88/FirstPrice.lean) | `dual` from the abstract `survives` hypothesis, `relative`, `power` and the logarithmic loss |
| [FirstAverage](lean/V88/FirstAverage.lean), [FirstGate](lean/V88/FirstGate.lean), [FirstLane](lean/V88/FirstLane.lean) | Finite sums, signs, shifts, the exact crossing and the second moment with passive coordinates |
| [FirstCircuit](lean/V88/FirstCircuit.lean), [FirstPath](lean/V88/FirstPath.lean) | Arbitrary finite gate routes, one common choice and the expansion in paths |
| [FirstResidue](lean/V88/FirstResidue.lean), [FirstJoint](lean/V88/FirstJoint.lean), [FirstTwo](lean/V88/FirstTwo.lean) | Integer sum along paths, the joint expansion and `simultaneous` |

In `simultaneous` a route is a reindexing into passive coordinates and a pair of active symbols. A valid triple of real gates sums to the identity and the third is even integral. The input $v$ is integral. For an arbitrary finite sequence of routes, nonnegative norm factors satisfying `Fits` and real cutoffs, there is one choice of shifts and signs for which **every** coordinate of the input minus the Many output lies within $\|v\|_2P(\mathrm{Few},u)$ of a multiple of $2^{\lceil nb\rceil_+}$. The direct real proof of (1) uses this result.

The grid specialization, geometry, passage to large sizes giving `survives`, complex circles, general ideals and application to the lower comparison are by hand. None of the linked external theorems is marked verified on this basis.

## 3 · Reproduction and review

Run `python3 -B diagnostics/tolerance88.py` for 62,174 checks or add `--large` for 306,424. The [script](../../diagnostics/tolerance88.py) enumerates all $64^2$ choices on two successive gates sharing one of three bits, with one or four integral inputs. The larger run checks 36 second moments and 131,072 output coordinates. It finds 121,536 coordinates where an individual summand with $G$ is fractional, while the combined high sum is divisible as required. It also checks the rank-one packing, slack and denominator examples in exact arithmetic. Counts overlap. These are controls on the calculation, with no numerical proxy for a general flat.

1. Check that the **whole** set of High words is removed before bounding Few, and that only one realization is used for all terms and places.
2. Check that $m$ stays fixed while the number of layers grows. The real size bound can use a large fixed exponent. The last addition is over count vectors, not individual orders.
3. For the code version, check the exact input needed on the boundary and the single choice of a lower $H$. No supremum is interchanged with a sum.
4. Next ask whether passing the rational test controls every extension of the geometry to a number field and what the exact-congruence test alone can recover.

[square]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/Framework/TensorValuations/LiouvilleFlats/CutAndInteriorCoordinatesLe.lean#L54-L60
[sum]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/Framework/TensorValuations/LiouvilleFlats/EncodeBound.lean#L15-L27
[high]: https://github.com/AndrewVSutherland/alpoge-anon-claude/blob/d4095ece07abc1a29b3b774a14932f72dc158b13/projects/14-l-function-zeros/src/P/Framework/TensorValuations/LabelSpaceGeometry/FlatProdSum.lean#L144-L159
[err]: https://hexagonmath.org/pdf/2612.04265v2#page=38
[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=27
