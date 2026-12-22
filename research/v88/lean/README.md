# Replaying V88

This is a separate comparison build, using the [V87 environment and source pins](../../v87/lean/README.md). It leaves the Astra project, its toolchain and its verification workflow intact. Use a clean checkout of `lsernau/abc-lean` at `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` as in those instructions. Run from this repository's root.

```sh
python3 -B research/v88/lean/replay.py ../abc-lean-v87
```

Optionally supply `--openai ../math` with the V87 pinned OpenAI files available under `../math/lean/`. The runner imports the V87 manifest and compatibility edits, checks the same hashes, builds and replays its modules and audit, then builds and replays the V88 modules with a new declaration audit. It checks the source lists against the module lists. `--output PATH` keeps the fresh build in a directory that must not exist beforehand. `--roots` also repeats the V87 upstream proof dependency check and compiles, audits and replays [the application to the imported AAC proof](Source88.lean).

| Module | What to check |
|---|---|
| [One](V88/One.lean) | The endpoint argument includes zero side lengths. The single-placement theorem quantifies over alphabets and reports after choosing the sites. It retains the translated copy. |
| [Relay](V88/Relay.lean) | The two ordinary upper bounds are proved separately on the actual layouts. In the OpenAI convention the centered price automatically includes the label at zero. AAC includes it explicitly. |
| [Six](V88/Six.lean) | The original six pairs, the rational witness and a strict bound for arbitrary orthonormal positions. |

[Audit88.lean](Audit88.lean) rejects new axioms or theorem dependencies beyond `propext`, `Classical.choice` and `Quot.sound` in the V88 modules. The main repository audit never implies verification of the hand arguments or this separate joint build. Read the Lean statement for each precise scope.

## From the actual crossing identity to a common coordinate system

[books.py](books.py) adds seven geometry and spectral files plus the unmodified `OAI.NumberTheory.ABC.Basic` at the same OpenAI pin to the previous manifest. The original source SHA-256 digests are checked before adaptation. Three files require proof-only edits on Mathlib 4.36. The runner also checks their resulting bytes. The edits qualify `Matrix.mul_apply`, add `Finsupp.single_apply` to a simplification, and specify the product type and membership proof in a convex-hull argument. No theorem statements are edited.

| Module | What to check |
|---|---|
| [Local](V88/Local.lean) | The box condition for a product of local multipliers is tested on each type, with the original seminorm and valuation. |
| [Matrix](V88/Matrix.lean) | Append a vector of ones, apply the multiplier and forget the old local index. This is a separate generalization of the operation used in Network. |
| [Network](V88/Network.lean) | The explicit five-wire network charges two local contractions, sums the internal index, and reads all four outer indices. |
| [Crossing](V88/Crossing.lean) | Evaluate an integral factorization in the ring. Include the two-term sum charge. |
| [Rates](V88/Rates.lean) | Use the actual OpenAI factor construction and logarithmic rates to remove the finite overhead. |
| [Rigidity](V88/Rigidity.lean) | Supply the eight positions, construct the normed structure, and invoke shifted crossing rigidity. |
| [Metric](V88/Metric.lean) | The vertical limit together with the parallelogram law identifies every squared length. |
| [Fixed](V88/Fixed.lean) | The same linear map works for all balanced translated experiments. The original experiment gets a common bound. |

## Partial checks for the six-pair improvement

[Detector](V88/Detector.lean) proves the signed indicator identity over the integers and its uniqueness rule for arbitrary finite words and a subgroup. [Gain](V88/Gain.lean) proves the bounds on the relay and the saving. `conditional_bound` takes the explicit sparse price inequality as a hypothesis. Neither module claims a formal derivation of the asymptotic price inequality.

## E · A finite comparison certificate

The following modules use the existing AAC package, in particular both transference theorems from `Lib.GeometryOfNumbers.Transference`. See [the certificate](../certificate.md) for all assumptions, including the integer-span cover of exceptional products. These modules concern finite integer vectors. The conversion of general number-field comparisons into these inputs remains a hand argument.

| Module | What to check |
|---|---|
| [Amplify](V88/Amplify.lean) | Minimal nonzero tuples admit perturbations by cheap spans. A nonzero integer forces a product lower bound. |
| [Lift](V88/Lift.lean) | Project the group modulo the cheap subspace and transfer short dual tests to short lifts. |
| [Integer](V88/Integer.lean) | Ordinary integer lattices and arbitrary exceptional spanning lists. |
| [Congruence](V88/Congruence.lean) | Integral multilinear assembly, operator bound, obstruction and simultaneous congruence with bounded error. |
| [Threshold](V88/Threshold.lean) | Variable costs per block and coefficient reduction without changing the error. |

## F · Exact test heights

The [integer examples](../slopes.md) have a separate finite proof.

* [Slope](V88/Slope.lean) and [Pairs](V88/Pairs.lean) give divisibility and construct witnesses on disjoint groups of slots.
* [Minimum](V88/Minimum.lean) transports the witnesses to arbitrary orderings and proves the least height for consecutive slopes.
* [Degree](V88/Degree.lean) detects the lowest nonzero coefficient from its complement. [Swap](V88/Swap.lean) gives the other exact minimum when the number of reversed slots is at most the larger of the ordinary slot count and $p$.

## G · Coefficient and field changes

The next modules use the actual AAC relations and functionals. See [the finite-place proof](../finite.md), [the number-field argument](../ground.md) and [the tests on the six pairs](../visible.md). The full comparison with ERH local prices, the greatest lift on arbitrary arrays, and the adelic laws remain hand work.

| Modules | What to check |
|---|---|
| [Weighted](V88/Weighted.lean), [LogHull](V88/LogHull.lean), [IntegralHull](V88/IntegralHull.lean) | Weighted elimination. Clear to the fraction field, test every linear functional and clear back. |
| [Change](V88/Change.lean), [Extend](V88/Extend.lean), [Constants](V88/Constants.lean) | Preserve and reflect comparisons for zero seminorms. Restrict, extend and characterize the constants of an actual local witness. |
| [Trace](V88/Trace.lean), [House](V88/House.lean), [Ground](V88/Ground.lean) | Preserve and reflect global tests along any number field extension and extend each functional. |
| [Tower](V88/Tower.lean) | Retain minimality, the norm and every old value simultaneously. |
| [Scalar](V88/Scalar.lean), [Visible](V88/Visible.lean), [Labels](V88/Labels.lean) | Exact scalar rule. Under local readability, propagate comparisons on the constants through arbitrary factors on either side. Apply to the original six cards. |

## Finite signed descent

Start at [Grid.finite](V88/FiniteImage.lean). It takes the AAC local hulls at every specified place and a particular image of a merged tensor with a common finite support for its input and output partitions. It gives the actual trivial-valuation test for this image at half the original logarithmic charge on the sum of squares. See [the precise losses and scope](../digits.md). In particular this is a finite assertion.

| Modules | What to check |
|---|---|
| [Signs](V88/Signs.lean), [Masks](V88/Masks.lean), [ComplexMasks](V88/ComplexMasks.lean) | The average of the exponential over the Boolean cube, simultaneous signing, exact binary recursion including the last term, then real and imaginary parts. |
| [Axis](V88/Axis.lean), [Ternary](V88/Ternary.lean) | Induct on the set of processed axes. Include every old digit choice in the new test family. Repeated local rows are assigned the same code. |
| [Decode](V88/Decode.lean), [Embedded](V88/Embedded.lean) | Reconstruct over any commutative ring, split a signed image into zero-one images, and bound a single expansion under every embedding. |
| [Pieces](V88/Pieces.lean), [Descent](V88/Descent.lean) | Apply AAC's descent and product formula to each signed term. The large integer multipliers are used after vanishing. |
| [Grid](V88/Grid.lean), [FiniteImage](V88/FiniteImage.lean) | Sum coincident samples first. Factor an AAC box into rows, verify that each unsigned replacement is a legal box, and apply descent. |

## Exact chain equations

The eight files here use only Mathlib and each other. [Twins](../twins.md) gives the reindexing into the first interface and the interpretation of the checks.

| Modules | What to check |
|---|---|
| [Exchange](V88/Exchange.lean), [Frame](V88/Frame.lean) | Two spans coincide by dimension at one initial label and again when combining all choices in that row. |
| [Factors](V88/Factors.lean), [Twins](V88/Twins.lean) | For any nonzero column entry the row span is determined. Varying the initial label preserves that span. There must be a full class of identical neighborhoods at **each** column. |
| [Interface](V88/Interface.lean), [SixChain](V88/SixChain.lean) | Deduce invertibility from the equations. Rule out the six pairs on every nonempty finite set of coordinates. |
| [Tail](V88/Tail.lean), [Squares](V88/Squares.lean) | Allow arbitrary sums over hidden inputs in the suffix, and test actual full recovery on complete squares by an explicit permutation. |

## Grouped rank inequality

[The proof guide](../ranks.md) explains the single-space argument and its relation to the hand proof with degenerate pairings. Each module below uses only Mathlib and the V88 material in this table or Exchange.

| Modules | What to check |
|---|---|
| [Excess](V88/Excess.lean), [Between](V88/Between.lean), [Distances](V88/Distances.lean) | Insertion of a subspace, upper and lower bounds for the sum of dimensions, then the directed distance sum over all pairs. |
| [Debt](V88/Debt.lean), [Position](V88/Position.lean) | Keep the common intersection while replacing each off-diagonal term. Account for the inherited column annihilator. |
| [Children](V88/Children.lean), [WordRanks](V88/WordRanks.lean) | Combine the two estimates without division. Induct on the first letter with the row and annihilator constraints on the remaining letters. |
| [Strips](V88/Strips.lean), [RankSum](V88/RankSum.lean) | Work in the row span, compare each submatrix rank with its dimension bound and finish with actual matrix ranks. |

## General price construction

The statement and proof guide are in [price.md](../price.md). This part uses no metric, so it works before treating the plane width.

| Modules | What to check |
|---|---|
| [Format](V88/Format.lean), [Legs](V88/Legs.lean) | Read an OpenAI layout by AAC partitions, use separation for entries and gluing to create all-ones outputs. |
| [Known](V88/Known.lean), [Fraction](V88/Fraction.lean), [Operations](V88/Operations.lean) | Restrict to finite slots, compare readable products, clear denominators and prove the field laws. |
| [Kernel](V88/Kernel.lean) | Require a bound only on the combined kernel. Construct `FlexPrice` using the imported definition. |
| [Orders](V88/Orders.lean), [Tag](V88/Tag.lean), [Untag](V88/Untag.lean) | Repeated products at a fixed count vector, the soft law for tagged sums at every width, the equivalence to disjoint blocks. |
| [FieldPrice](V88/FieldPrice.lean), [RingPrice](V88/RingPrice.lean) | Produce `Price (rate F) α` over a fraction field. Specialize at the trivial absolute value on a number field and check the rule on all arrays. |

## Plane width and the actual ColdPrice

[The proof guide](../cold.md) gives the statement, assumptions and boundary.

| Modules | What to check |
|---|---|
| [Radon](V88/Radon.lean), [Minkowski](V88/Minkowski.lean) | Reduce to triples by a Radon partition. Prove the hull identity by reflection of the meeting point. |
| [GaussianWidth](V88/GaussianWidth.lean), [Polygon](V88/Polygon.lean), [AllWidths](V88/AllWidths.lean) | Prove the two four-point identities, then compare the exact Gaussian width and AAC rate after calibration. |
| [Dilation](V88/Dilation.lean), [Cold](V88/Cold.lean) | Commute site pushes and pass homogeneity to all field arrays. Construct a `ColdPrice K` and prove its value formula. |

## Ordered words, a single prime and two integer errors

[The proof guide](../transfer.md) separates the exact abstract Lean signature from the remaining translation.

| Modules | What to check |
|---|---|
| [Collect](V88/Collect.lean), [Tilt](V88/Tilt.lean) | Prove integral divisibility and regrouping for the same selected tensor. Apply the normalized cost laws once per ordered subset. |
| [Retention](V88/Retention.lean) | From the single-prime power hypothesis obtain the finite bound for every $z>1$. |
| [Covers](V88/Covers.lean), [Carry](V88/Carry.lean) | Apply that estimate to two integral arrays and control both absolute sums. |
| [TwoError](V88/TwoError.lean) | Pass from bounded denominator growth at each slack to order preservation. |

## The weighted Liouville condition

[The guide](../groundtests.md) explains the exact equivalences in the Sernau–Claude source. The further comparison with the OpenAI inequality is [by hand](../bidirectional.md).

| Modules | What to check |
|---|---|
| [Center](V88/Center.lean), [SmallIdeal](V88/SmallIdeal.lean), [Charges](V88/Charges.lean) | Classify the restricted absolute value, construct a small nonzero integer of prescribed minimum order, and bound the combined weight at every prime. |
| [LocalBounds](V88/LocalBounds.lean), [Distinct](V88/Distinct.lean) | Reflect local implications in the ground ring. Maximize the positive loss per unit of rate within each fiber. |
| [PrimeFamily](V88/PrimeFamily.lean), [Liouville](V88/Liouville.lean) | Allow different rates, normalize one family in the other direction, recover the original weighted predicate. |
| [PrimeTests](V88/PrimeTests.lean), [Unpinned](V88/Unpinned.lean) | Remove the trivial test by the scalar argument. Apply AAC duality with no wire equalities in the local bounds. |

## Simultaneous optimization

| Modules | What to check |
|---|---|
| [Exposure](V88/Exposure.lean), [Fiber](V88/Fiber.lean) | Prove strictness of the binary relative-entropy penalty and the compact selection statement for an upper semicontinuous score. The approximation by actual prime products in [expose](../expose.md) remains by hand. |
| [Orthant](V88/Orthant.lean) | Use density of normalized integer multiplicities, compact projection and separation from the positive orthant. |
| [Thresholds](V88/Thresholds.lean) | Allow arbitrary index sets and finite truncations that charge a growing set of places. |
| [Saturation](V88/Saturation.lean) | Prove the exact threshold criterion of [saturation](../saturation.md) for a compact space with continuous truncated scores, common mixing, additivity and monotonicity of the truncation. The instantiation with probabilities on arithmetic prices is by hand. |

## The binary square

See [the proof map](../fusionchecks.md) for formulas and remaining hand steps. This is a separate theorem about the weaker geometric axioms underlying the two arithmetic methods.

| Modules | What to check |
|---|---|
| [BinaryForms](V88/BinaryForms.lean), [Degrees](V88/Degrees.lean), [Intertwine](V88/Intertwine.lean) | Matrix action on binary forms, invariant subspace and quotient in the explicit example. |
| [DualBlocks](V88/DualBlocks.lean), [WordQuotient](V88/WordQuotient.lean) | Common relation from adjugates over a ring, nonsingularity at every depth and the finite-dimensional kernel and quotient in the binary case. |
| [Concave](V88/Concave.lean), [FarTerminals](V88/FarTerminals.lean) | Nonnegative concave sequence, equality case and separate limits at each degree. |
| [BlockSum](V88/BlockSum.lean), [SquareTest](V88/SquareTest.lean) | Infer the weighted average from the binomial inequalities and give a conditional bound from the five finite estimates. |

## AG · Arbitrary alphabets and tilted directions

[Proof boundary and index conventions](../obliquechecks.md) · [Main statement](../oblique.md)

| Modules | What to check |
|---|---|
| [AppendLetter](V88/AppendLetter.lean), [RelationBlock](V88/RelationBlock.lean), [NextBlock](V88/NextBlock.lean) | Injections, common relation subspace and induced action. |
| [FullAction](V88/FullAction.lean), [Frames](V88/Frames.lean), [Normalize](V88/Normalize.lean) | Full ranks, the entire sequence and normalization from an integral lift. |
| [Escape](V88/Escape.lean), [Rays](V88/Rays.lean), [TiltedLimit](V88/TiltedLimit.lean), [Angles](V88/Angles.lean) | Nonnegative recurrence, movement along a ray, real price tests, optimized lower bound. |
| [TowerBound](V88/TowerBound.lean) | From identity reduction **and the five price tests** to $1+\sqrt5$ bits. |

## AH · A fixed price for all the code tests

[Review guide and exact controls](../portchecks.md) · [Statement](../individual.md)

| Modules | What to check |
|---|---|
| [Minorant](V88/Minorant.lean) | One arithmetic AAC minimum with the same normalized plane and an OpenAI cold price below every original field evaluation. |
| [SplitDigits](V88/SplitDigits.lean), [Schedule](V88/Schedule.lean) | One digit reversal for all splits, strict direction of dependencies, unique evaluation. |
| [PortFlux](V88/PortFlux.lean) | Cancellation of the check contributions in opposite directions. |
| [PortSigns](V88/PortSigns.lean), [PortRMS](V88/PortRMS.lean) | Sign orthogonality and the second moment conditional on the permutation choices. |

## AI · Agreement on codes at each place

[Scope and controls](../capchecks.md) · [Theorem](../codeagreement.md)

| Modules | What to check |
|---|---|
| [CommonMask](V88/CommonMask.lean), [PlaceBalance](V88/PlaceBalance.lean) | Simultaneous energy selection and the isolated infinite-place estimate with the order of the two limits. |
| [Upgrade](V88/Upgrade.lean), [LiftCaps](V88/LiftCaps.lean) | From assumptions on the finite inequalities and compact family to a common improvement with prescribed caps. |

## AJ · Reversible conversion and the finite prime test

[Reproduction and the boundary of the proof](../phasechecks.md) · [Statement](../catalyst.md)

| Modules | What to check |
|---|---|
| [FourSquares](V88/FourSquares.lean), [Pairing](V88/Pairing.lean), [Shear](V88/Shear.lean), [Converter](V88/Converter.lean), [Polar](V88/Polar.lean) | Matrix and module calculations including even moduli. |
| [Quadratic](V88/Quadratic.lean), [NaturalCopies](V88/NaturalCopies.lean), [ExtendPhase](V88/ExtendPhase.lean), [LocalPhase](V88/LocalPhase.lean), [Nine](V88/Nine.lean) | Reversible site maps and character corrections on one code, including fourth-root phases on a binary alphabet. |
| [FourierCode](V88/FourierCode.lean), [CharRank](V88/CharRank.lean), [LossScale](V88/LossScale.lean) | Separate Fourier sum, rank and strictness arguments. |

## AK · Character tables on two sets of sites

[Checks and limits of the formal result](../profilechecks.md) · [Statement](../twoletters.md)

| Modules | What to check |
|---|---|
| [ProbeLoss](V88/ProbeLoss.lean) | Diminishing returns and the signed error of computing joint gains separately. |
| [Multipliers](V88/Multipliers.lean) | The discrete extrusion and cosine recurrence implications. |
| [Intersections](V88/Intersections.lean) | Projection, alternating sums and the one-sided error bound. |

## AL · Linear reports and scored exterior powers

[Checks and limits of the formal result](../alphabetchecks.md) · [Statement](../alphabet.md)

| Modules | What to check |
|---|---|
| [ReducePowers](V88/ReducePowers.lean), [ColumnMaps](V88/ColumnMaps.lean) | Copy and shear as matrices over a ring. |
| [SteepLine](V88/SteepLine.lean), [Greedy](V88/Greedy.lean) | The interpolation point and one greedy set preserving all upper ranks. |
| [TailCount](V88/TailCount.lean), [Clip](V88/Clip.lean), [Optimal](V88/Optimal.lean) | From arbitrary finite threshold counts to actual maximum weights. |
| [RequireColumn](V88/RequireColumn.lean), [DeleteContract](V88/DeleteContract.lean) | Pinning a nonzero column and the exact correction on deleting and contracting it. |

## AM · A complete record at one site

[Reproduction and scope](../recordchecks.md) · [Statement](../record.md)

| Modules | What to check |
|---|---|
| [RecordTest](V88/RecordTest.lean), [RecordInf](V88/RecordInf.lean) | Finite thresholds, eventual failure, normalized infimum and intercept. |
| [StackBound](V88/StackBound.lean), [StackTest](V88/StackTest.lean) | Fold arithmetic and the compound implication from finite weighted inequalities. |
| [RecordFamily](V88/RecordFamily.lean) | Selection on the maximizing geometric fiber. |
| [RowIdeal](V88/RowIdeal.lean), [BalancedRows](V88/BalancedRows.lean) | Local-global matrix maps and integer blocks preserving the Euclidean cost. |

## AN · Cost of linear reports at one site

[Reproduction and scope](../chargedchecks.md) · [Statement](../charged.md)

| Modules | What to check |
|---|---|
| [Charges](V88/Charges.lean), [WordRanks](V88/WordRanks.lean), [WordQuotient](V88/WordQuotient.lean) | Word costs and descent to the quotient. |
| [WordRows](V88/WordRows.lean), [DigitCost](V88/DigitCost.lean) | Supply on character coordinates and the digit criterion with basis words available. |
| [CarryDigit](V88/CarryDigit.lean), [CarryMoments](V88/CarryMoments.lean), [CarryProduct](V88/CarryProduct.lean), [CarrySeparate](V88/CarrySeparate.lean), [CarryDepth](V88/CarryDepth.lean) | Lucas selector, vanishing on low degrees and nonvanishing on the carry, with the input size chosen at each prime and depth. |

## AO · Three calculations with one determinant function

[Reproduction and scope](../valuationchecks.md) · [Hand proof](../calculus.md)

| Modules | What to check |
|---|---|
| [MinorTerm](V88/MinorTerm.lean), [BasisPrice](V88/BasisPrice.lean), [ThresholdMinor](V88/ThresholdMinor.lean) | Determinant expansion, valuation, choice of pivot, attainment and threshold at a maximizing basis. |
| [Extrusion](V88/Extrusion.lean), [DyadicLaw](V88/DyadicLaw.lean) | Segment increment under explicit hypotheses and exact series of projection tails. |
| [HingePrefix](V88/HingePrefix.lean), [TentRows](V88/TentRows.lean) | Convex duality of a sorted list and recovery from polynomial tent responses. |

## AP · Exact degree requests

[Reproduction and scope](../sectorchecks.md) · [Theorem](../sector.md)

| Modules | What to check |
|---|---|
| [DemandRank](V88/DemandRank.lean), [DemandPick](V88/DemandPick.lean) | Unions of tight sets, shrinking a request and independent representatives. |
| [DemandColor](V88/DemandColor.lean), [DemandMix](V88/DemandMix.lean) | Direct-sum colors, fractional covering and the exact partition into bases. |

## AQ · Three cuts of a single abc tensor

[What is mechanized](../markchecks.md) · [Main claims](../marks.md)

| Modules | What to check |
|---|---|
| [PairBalance](V88/PairBalance.lean) | Simultaneous centering and the pointwise comparison of opposite directions. |
| [TwoEnds](V88/TwoEnds.lean), [PrimeMass](V88/PrimeMass.lean) | Both limits and the product identities over the actual prime factors. |
| [MarkedProduct](V88/MarkedProduct.lean), [MarkedEstimate](V88/MarkedEstimate.lean) | Coprime addition, the natural radical and equivalence of the two scalar estimates. |
| [WedgeTail](V88/WedgeTail.lean), [RankTail](V88/RankTail.lean) | Binomial moment, selected mass, logarithmic rank bound and absorption. |

## AR · Linear identities and the remaining quadratic condition

[Scope and diagnostics](../pairedchecks.md) · [Counterexamples](../linearspan.md)

| Modules | What to check |
|---|---|
| [RankOneWord](V88/RankOneWord.lean), [WordLine](V88/WordLine.lean) | Factorization from minors and a cyclic symmetry. The three-term relation on a product and on sums. |
| [PairUpdate](V88/PairUpdate.lean) | Determinants of the two rank-one updates and the rank of the outer product. |
| [GapPolynomial](V88/GapPolynomial.lean), [SparseCuts](V88/SparseCuts.lean) | Recurrence implications on a short interval, logarithmic rank losses and exclusion of an additive constant. |

## AS · Positive mixtures on the actual addition line

[Scope and diagnostics](../mixchecks.md) · [Results and bounds](../positive.md)

| Modules | What to check |
|---|---|
| [DivisionRolle](V88/DivisionRolle.lean), [PositiveRays](V88/PositiveRays.lean) | Root counts with multiplicity after dividing by a power. Induction on the number of powers. |
| [RayMoments](V88/RayMoments.lean), [RayChannel](V88/RayChannel.lean) | Normalized readings, degrees, root multiplicity and joint prefix bound. |
| [BinomialRatio](V88/BinomialRatio.lean), [LossGroups](V88/LossGroups.lean) | Strict coefficient ratios on two positive points, modular separation and simultaneous losses. |

## AT · The fixed four-by-four criterion

[Statement](../fourtest.md) · [Index of all thirteen modules and the optional application](../fourchecks.md)

The normal comparison build proves `V88.SixPoint.fixed_size` and `V88.SixPoint.openai_fixed` in both directions. It also proves `V88.SixPoint.test_fails` at and below the boundary. The additional `--roots` pass applies these to the pinned AAC theorem. It does not import the separate OpenAI proof. The actual statement module is included in both modes.

## AU · Joint arithmetic profiles

[Three modules and their assumptions](../contactchecks.md) · [Classification](../contacts.md)

The rational bound uses the actual OpenAI definition. The recurrence and finite error lemmas are abstract. The number-field construction remains outside the formalization.

## AV · Changes of representation

[Five modules and assumptions](../coverchecks.md) · [Scaled discrepancy](../allcovers.md) · [Degree filtration](../readmarks.md)

The rank statement works over an arbitrary field. The geometric existence of the covers and the passage to limiting arithmetic readings remain hand arguments. The Lean score theorem is conditional on the explicit coverage hypotheses.

## AW · Stable inversion and its obstruction

[Eleven modules and their assumptions](../viewchecks.md) · [Theorem](../threeviews.md) · [Reconstruction](../viewinverse.md)

The decoder in `DiskFamily` acts on the sphere and the full space of absolutely summable signed data. Arithmetic realization of inputs and the transfer of the general alternating-path argument to every quadratic map are hand steps.

## AX · One aggregate matrix loss

[Six modules and the numerical tests](../paddingchecks.md) · [Construction](../padding.md) · [Limitations](../paddingfield.md)

The one-sample theorem in `PriceDecode` has explicit degree, size and denominator hypotheses. The number-field interpretation of those hypotheses remains a hand argument.

## AY–BG · Common rows, arithmetic observations and common laws

* [The factorial estimate](../ladderchecks.md), [matching](../matchedchecks.md) and [the scalar Gram identity](../tightchecks.md) have distinct formal scopes.
* [The two additivity tests](../stable.md), [the direct-sum discrepancy](../gapchecks.md), [the binary measurements](../binarychecks.md) and [the order recovery](../orderchecks.md) concern values, maximizers and distributions under different assumptions.
* [The cycle criterion](../cyclechecks.md) includes finite convex separation and a local law identification theorem. The arithmetic realization and the localization at fixed parameter pairs are hand arguments.

The runner checks the order of local imports before the upstream build. In particular `LadderRound` must precede `LadderTel` in a clean build. The local module count includes proofs in the separate V88 replay. It is not a count of verified registry entries.

## BH–BP · Precision, moving wires and two crossing examples

* [Wire gaps](../wire.md), [higher precision lifts](../deepchecks.md) and [common shifts](../movechecks.md) concern how arithmetic information survives rescaling.
* [The two-pair example](../pairchecks.md), [sign relabellings](../walshchecks.md), [real errors](../shortchecks.md), [exact equality](../exactchecks.md) and [the diagonal height tradeoff](../volumechecks.md) have different restrictions on the maps.

## BQ · A modular flat below a given flat

[Six modules](../lowerchecks.md) check the abstract selection and two-factor criterion. [The square application](../lower.md) is a hand argument. The full arithmetic estimates require the cited sources. Neither the additive selection theorem nor the interface construction by itself proves those estimates.

## BR–CB · Further comparisons

* [Tolerance](../tolerance.md), [field ascent](../ascentchecks.md) and [ordered extension](../fieldorderchecks.md) distinguish existence below an upper geometry from retention of a prescribed lower one.
* [Unit readings](../unitrow.md), [the quadratic grid](../quadgrid.md), [matrix readings](../matrixread.md) and [polynomial controls](../repeatchecks.md) work with different types of prescribed operations and observations.
* [Uniform stability](../stabilitychecks.md) and [first-order optimization](../frequencychecks.md) distinguish a bound from an exact minimum.
* [Complementary trace arrays](../tracegapchecks.md) and [the finite recovery theorem](../lossgridchecks.md) separate the abstract numerical results from their hand application to Galois extensions.
