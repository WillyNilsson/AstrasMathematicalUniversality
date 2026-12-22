# V88 · Checks and handoff

The [replay instructions](lean/README.md) cover the separate Lean 4.36 comparison. The main repository retains its toolchain and established verification levels. All new entries are partial or conjectured. The hand proofs need independent review.

## A–B · Calibration and complete helpers

```sh
python3 -B diagnostics/check88.py
python3 -B diagnostics/check88.py --all-pairs
python3 -B scripts/numerics.py
python3 -B scripts/verify.py --registry-only
python3 -B scripts/verify.py
lake env leanchecker -v Astra
```

[check88.py](../../diagnostics/check88.py) uses the standard library only. Its quick run checks 7,271 cases. The extended run checks 83,036 cases, counted as follows.

* 4,396 cone and 33,468 intersection direction checks with exact rational arithmetic. The independent reports are put at the coordinate basis. We check all subsets through size three of the nonzero lattice points in $[-1,2]^2$, plus 500 seeded rational lists (seed 8801). Both directions of every normal to a difference of sites or proposed helper are tested. Within an angular sector the support functions and their orderings are linear. This includes coincident sites, entire segments in the convex hull and separation by a narrow cone.
* 44,135 samples over 455 positive four-gap patterns on a half-circle divided into 16 intervals. For a fixed smooth non-elliptic norm, 51 bisections locate the third boundary point to residual below $10^{-12}$. The second angle must increase and the fourth residual must attain both signs beyond $10^{-8}$. This tests the moving-point argument in one norm.
* 34 quartic checks, including all 32 sign choices of the sampled errors with tolerance $10^{-12}$, and two rational inequalities for the mismatch threshold.
* 1,003 checks of the optimized relay value, including 1,001 equally spaced distances from 0 to 2 with slack $10^{-14}$, the algebraic formula to $2\cdot10^{-15}$, and the strict improvement. The formal numerical inequality uses Lean rational enclosures.

**Review first.** Check the orientation and area step in [directions §2](directions.md), then the two mixed signs in [relay §2](relay.md). Verify that the bound concerns exactly the original two reports. The full translated experiment appears only in the calibration result and the derivation of the inherited lower bound. Keep the two separate when testing a new strategy.

## C · The crossing calculation

```sh
python3 -B diagnostics/crossing88.py
python3 -B diagnostics/crossing88.py --all-pairs
```

[crossing88.py](../../diagnostics/crossing88.py) uses integers and fractions throughout. There are 1,797 quick and 27,909 extended checks. In the extended run there are 81 tiny crossing checks, three rational inequalities rejecting the quartic norm, 27,096 checks of merged images and forms for powers through four (seed 8803), and 729 residual checks in a deliberately tilted quadratic geometry. A nonzero residual slope is consistent with the parallelogram law but violates the required limit.

**Review first.** For binary indices the identity $\delta_{ij}\delta_{ab}=(a-i)(b-j)+\delta_{ib}\delta_{aj}$ uses two rank-one cuts. With endpoints at the signed coordinate vectors the original costs four bits of wire. Each individual routing costs at most $2\sqrt2$ by placing its centers at the appropriate midpoints. Dropping the sum charge at finite size would therefore be wrong. Check that [Rates](lean/V88/Rates.lean) divides by the growing rate only after [Crossing](lean/V88/Crossing.lean) has included this charge. Then review the difference between equality of the duplicated experiments and a common upper bound for the unmodified ones.

## D · Partial vector messages

```sh
python3 -B diagnostics/linear88.py --all-pairs
python3 -B diagnostics/group88.py --all-pairs
python3 -B diagnostics/limits88.py
```

The 34,275 quick and 738,080 extended [linear checks](../../diagnostics/linear88.py) use integer matrices, deterministic sampling with seed 8802 and rational log enclosures. The extended run covers 551,880 determinant and sign cases, 119,743 unique-cell, covering and relabeling cases, 66,449 expansion and omission cases, and eight cost comparisons. The [group checks](../../diagnostics/group88.py) count 3,022 quick and 201,174 extended cases including full unique-cell comparisons through length 12 in the extended run and exact weight bounds through length 24. At length 12 all 27 shifts shared the same 3,686 surviving differences out of 4,096. The [4,688 list checks](../../diagnostics/limits88.py) cover 328 spanning two-coordinate dictionaries over the binary field, four support and square tests, and 4,356 ordered pairs of binary polynomial subspaces. No Monte Carlo estimate of the tensor price is used.

**Review first.** Follow the shift label at every site and check that it is available when a permutation depends on it. Track the first covering index at the center to avoid cancellation in finite characteristic. Then check the charge for sharing the expansion index across the cut corner. The two small Lean modules check the determinant and the last numerical implication. Filling in the conversion between them remains a separate formalization task.

## E · Comparison tests and integer amplification

```sh
python3 -B diagnostics/comparison88.py
python3 -B diagnostics/comparison88.py --all-pairs
```

[comparison88.py](../../diagnostics/comparison88.py) has 23,503 quick checks and 643,530 extended checks. In the extended run there are 8,608 checks of trace and integral coordinates, 7,401 of projected lifts and obstructing forms, 131,054 of seed coarsening, 2,259 of the two error terms and 363,825 of balanced word counts. The same suite includes controls for subsequent arithmetic tests with 12,004 weighted minors, 3,248 finite normalizations, 2,701 Gauss limits, 46,872 matrix estimates and 65,558 directional checks. Seeds are 8807 and 8808. Arithmetic is exact except for directional integrals, whose tolerances are explicit in the code.

**Review first.** In [the modular proof](modular.md), keep the finite list independent of the test exponent. Check the order of the height and mass choices, the domain of the fallback, the treatment of output indices outside the image of a merge and the distinction between ordinary zero-one images and compositions. Then check §§1–4 of [the block argument](blocks.md) against [the Lean certificate](certificate.md). The latter uses an absolute coefficient sum, adequate with exponential dimension. A reviewer can evaluate this part independently of §5, which uses an external height proof for an additional conditional implication.

## F · Minimum integral test height

```sh
python3 -B diagnostics/slopes88.py
python3 -B diagnostics/slopes88.py --all-pairs
```

The 11,491 quick and 140,285 extended checks are exact. In the extended run there are 829 box-feasibility and negative-control cases, 139,302 checks of factored forms and 154 of the all-reversed example. The coefficient search visits only the boxes selected by the explicit size cutoff. The construction tests reach seven blocks at $M=1,3,10^{12}+39$. The all-reversed control reaches twelve blocks. No search is used as a proof of optimality.

**Review first.** Distinguish fewer than $p$ free blocks from at most $p$. In [the two minima](slopes.md) the second formula has a range restriction. Check the lowest-coefficient argument in §5 independently of the formally proved range. In applications to E, the size of the cheap vectors must be bounded before the required test exponent is chosen.

## G · Weighted tests, field changes and readable coefficients

```sh
python3 -B diagnostics/gauss88.py
python3 -B diagnostics/gauss88.py --all-pairs
```

[gauss88.py](../../diagnostics/gauss88.py) has 3,903 quick checks and 122,209 extended checks. In the extended run there are 8,000 checks of weighted elimination using exact rational arithmetic and seed 8811. The procedure must return either valid coefficients or a strict separating row, also for singular inputs and bounds equal to zero. The 2,228 interpolation checks include the collapse of distinct monomials on the units of small residue fields and recovery using a transcendental residue. The 111,981 remaining cases include six-card counts through length six, paired weights, the sign counterexample and the trace multiplier. No numerical tolerances are used.

**Review first.** Distinguish the zero seminorm in [finite](finite.md) from the house in [ground](ground.md). For [the greatest lift](characters.md) check the order of quantifiers. The same extension has to approximate two suprema, so optimization separately for each tensor would not suffice. For [the original reports](visible.md) the two prices must agree on constant classes before adding any readable weights. [The Lean statement](lean/V88/Labels.lean) imposes this explicitly. A high-priority remaining question is whether a common set of prices determines the same simultaneous arithmetic bounds or even a preferred law.

## H · Direct arithmetic comparison and signed reconstruction

```sh
python3 -B diagnostics/digits88.py --all-pairs
python3 -B diagnostics/operator88.py --all-pairs
```

[digits88.py](../../diagnostics/digits88.py) has 4,156 quick and 39,509 extended checks, with seeds 8812 and 8813. Extended counts are 4,776 on signed masks, 3,924 on two-stage matrix reconstruction including residuals, 29,404 on aggregation and visible splits, and 1,405 on output maps and power costs. The tests use exact integers and fractions. For $m$ test vectors the squared signing cutoff uses $4(69/100)\lfloor\log_2(8m)\rfloor\le4\log(8m)$. Each search fails after 128 unsuccessful trials. Its outcome is independent evidence only.

[operator88.py](../../diagnostics/operator88.py) has 19,029 quick and 326,278 extended checks with seed 8809. Extended counts are 7,141 product-norm, 89,760 marginal-type and 229,377 ordering checks. Rational exponents are cleared by powers. In the last group the increasing order is a negative control for the required decreasing order.

**Review first.** Trace the strict inequality in [digits §3](digits.md), then the dimension loss in [square §§3–4](square.md). Check the modified norm on the full array including repeated samples. In [the spreading proof](square.md), test every use of a mass split and the two different constants. Finally check that [the simultaneous selection](combined.md) uses a common spread and the same local price within a product. For an independent route to the ordinary Frobenius bound see [blocks §5](blocks.md). That route alone gives no proof of the strengthened estimate here.

## I · Handoff on the finite theorem

Start with [Grid.finite](lean/V88/FiniteImage.lean) and [the explicit constants](digits.md). In [Descent](lean/V88/Descent.lean) verify the union of lists, the use of strict slack, and the order of quantifiers. In [Grid](lean/V88/Grid.lean) the same input row at two outputs must get the same code. Check how this condition forces every unsigned piece to be an actual box. The numerical script above also tests a stricter cutoff on its sampled remainders. The analytic estimate for the remainder is the one in [Masks](lean/V88/Masks.lean).

The next verification target is the arbitrary-output step, including the cost of pulling a form back to a full product and the exact binary decomposition after a merge. The signed proof by itself has a constant depending on $|X|$.

## J · Handoff on linear joins and other relations

Run the following from the repository root.

```sh
python3 -B diagnostics/relations88.py
python3 -B diagnostics/states88.py
python3 -B diagnostics/boundary88.py --all-pairs
```

* The [relation checks](../../diagnostics/relations88.py) cover 639 exact polynomial tests, 162 requests on an irregular relation with 165 collisions in five families (seed 8802), and all 180 full-support biregular relations up to four letters on each side.
* The [state checks](../../diagnostics/states88.py) cover 55,905 assignments on 183 group relations, 47,988 on the first three powers of the six pairs, and 1,134 deletion and permutation choices. The support and dimension tests applied to the latter are necessary conditions.
* The [boundary checks](../../diagnostics/boundary88.py) use 66,903 cases normally and 2,611,140 with `--all-pairs`. The latter consist of 2,368,440 transitions, 3,629 rectangle choices up to translation and 239,071 binary product dictionaries. There are 1,254 nontrivial equality cases for the binary bound. An initial test expecting equality for the factor two over the binary field failed. The reason and the better factor $3/2$ are in [deficit §3](deficit.md). All three scripts use exact integer arithmetic.

**Review first.** In [the upper bound](puncture.md) take a single common quotient after choosing pivot sets, and check independence across rows before combining lists. In [the sharp example](boundary.md) compare the table at a column and its predecessor. In [the loss-of-rank argument](deficit.md) check the block rank drop, then the matching for each target separately. In [the relation construction](relations.md) check the order of coefficient extraction and the independence of the permutations across labels. The natural next question on the six pairs is whether a chain with only a final invertibility condition has the same obstruction.

## K · Handoff on the final-state problem

```sh
python3 -B diagnostics/paths88.py --all-pairs
```

[paths88.py](../../diagnostics/paths88.py) gives 386,481 quick and 688,137 extended checks. It tests necessary subspace conditions over the binary field. For the six pairs with a test endpoint space of dimension three, 21 of 304,045 choices passed the support condition and none passed the line condition as well. A control on two disjoint complete squares has 18 choices passing both tests out of 377,825. This exercises the dimension obstruction with small test spaces, without enumerating all local maps.

The remaining extended checks comprise 2,000 weighted rectangles, 384 path ensembles with up to five steps, 3,881 tangent triangles and two entropy comparisons. The script uses seeds $88000+n$ and $88190$. It evaluates integer powers or exact fractions for all decisions. The entropy tests use $\exp(mH)$ on populations of size $m$. In particular the probe law in [paths §4](paths.md) has the claimed entropy and mutual information separately.

**Review first.** Check [chain §2](chain.md) against the actual overlapping site positions, including the absence of the first column label from the later observers. Then compare the two dimensions in §3, the closed incidence condition in §4 and the projections on two different subspaces in §5. In [paths §§1–3](paths.md), the path distribution is uniform conditional on each required word. There is no assumption of independent inputs. Check the cancellation of the path-conditioned entropies in (2). The absolute error normalization in one argument and the support-size hypothesis in the other cannot be interchanged.

## L · Recovery on a regular graph

[The Lean replay](lean/README.md) includes eight modules on this calculation. First check [Tail.Output](lean/V88/Tail.lean) against the shared sites of [chain §1](chain.md). Check that the input and target label orders differ in [Squares](lean/V88/Squares.lean), which constructs an actual permissible map. [Exact.twins](lean/V88/Interface.lean) only needs injectivity of the updates. It imposes a condition on every column. For the six pairs, [six_tail](lean/V88/Tail.lean) uses dimension $6^n$ at the initial endpoint and unrestricted dimension at the final one.

The graph classification in [twins.md](twins.md) is in part a hand argument. The dimension test and both explicit families are checked in Lean. No density, quantitative error or limiting statement follows from these eight files alone.

## M · The three links

```sh
python3 -B diagnostics/links88.py --all-pairs
```

[links88.py](../../diagnostics/links88.py) reports 9,981 quick and 16,289 extended checks. The extended total includes 9,326 subtriangles in the two certificates, nine exact numerical comparisons, 38 tests of the two-copy example, 3,136 binary matrices on the six-pair supports and 3,780 projection counts over the binary field. Seeds 88036 and 88037 fix the random choices. Powers of rational numbers are rounded by integer tests. A floating-point guess only initializes the integer search. The price comparisons use the first 64 terms of the atanh series and a rational upper bound on the positive tail.

**Review first.** In [links §2](links.md) the distinction between coverage and assignment matters for arbitrary changes of basis. Check the collision argument in §4 and the two exponents in §5. In [spare §3](spare.md) the set of discarded coordinates depends on a generic matrix. Only finitely many candidate subspaces are needed in (2). The projection checks test the rank count on coordinate projections. They do not model general specialization over a finite field. All claims in M are outside the Lean audit.

## N · Dense maps and their limits

```sh
python3 -B diagnostics/slabs88.py --all-pairs
```

[slabs88.py](../../diagnostics/slabs88.py) reports 51,001 quick and 73,206 extended checks. These include all 49,216 admissible pairing and subspace configurations for one ternary position in two binary planes. The counts at ranks zero, one and two are 10,609, 29,169 and 9,438. Every alphabet size from two to six is tested for the subspace distance inequality in that plane in the extended run.

The remaining extended tests are 1,816 checks of matrix strips and examples attaining the rank bound, 2,646 graph and envelope tests and three comparisons for the finite dimension gap. These include binary reconstruction through four ternary coordinates, all subsets through two coordinates and the endpoints of every profile interval through depth 13 for six ratios. Seeds 88038 and 88039 fix the samples. All decisions use integers or fractions.

**Review first.** In [the observer argument](observer.md) check the pullback of both annihilating subspaces, then compare the definition of the graph boundary against Theorems 1 and 10 of [Brakensiek](https://arxiv.org/abs/1702.04432). The choice of address in §3 optimizes the profile test. In [the center argument](slabs.md) check (4) on degenerate pairings, then confirm that the selected pivot entries actually recover both strips and that (8) persists in the closure. The numerical tests establish none of the algebraic geometry independently.

## O · Grouped rank theorem

The [replay](lean/README.md) includes nine modules from Excess through RankSum. Compare [the single-space proof](ranks.md) with the two-space argument in [slabs §1](slabs.md). The last statement uses Mathlib submatrices with rows and columns indexed by subtypes of the original labels. The hypotheses permit repeated words and zero rows. The diagnostics in N retain the separate finite tests. No audit entry covers the algebraic geometry applications.

## P · Directional entropy and separate motions

```sh
python3 -B diagnostics/motion88.py --all-pairs
```

[motion88.py](../../diagnostics/motion88.py) reports 1,786 quick and 26,356 extended checks. The bounds on the constants and (8) of [sixloss](sixloss.md) use fractions and integer square roots. The 159 intervals have certified margin at least $0.000939$ after rounding. In the extended run there are 8,188 cases of the two arcs, 18,001 tests of the mixed area estimate against a segment and randomly generated convex hulls including 2,847 triangles, and six entropy and incidence checks. The floating tests use seed 88040 where randomized, absolute tolerance $10^{-12}$ for the arc formulas, $10^{-11}$ for the profile inequality and $10^{-10}$ for the limiting entropy ratio at $\epsilon=10^{-100}$. The profile inputs are integrated fractions of two arcs. No tensor functional is evaluated.

**Review first.** Check the placement of the chord in [exponent §2](exponent.md) when one radius vanishes. In [movable §1](movable.md) the starting copy at each site must be an actual point of the spread. Verify the order of the liminf and finite-prime selection in §3. In [sixloss §§2–4](sixloss.md) the hull shortcut uses oriented costs. Taking an arbitrary point order could invalidate that estimate for a nonsymmetric shape. Distinguish the linear estimate in $\Delta$ from the stronger exact-contact statement in §5. No declaration in the joint Lean audit covers these hand arguments.

## Q · A general Price in Lean

Review [Format.price](lean/V88/FieldPrice.lean), [Format.on_ring](lean/V88/FieldPrice.lean) and [Format.clear_value](lean/V88/RingPrice.lean) in the joint audit. The finite-site example is no longer needed to establish the passage from one definition to the other at the AAC width. Inspect the joint product inequality in [Kernel](lean/V88/Kernel.lean), the width-zero branch of [Tag](lean/V88/Tag.lean) and the tag map on nonzero samples in [Untag](lean/V88/Untag.lean). See [scope](price.md). No new numerical test is used for this implication.

## R · The plane construction

Inspect [cold_field](lean/V88/Cold.lean) for the value on the original coefficients. Check how [the reduction](lean/V88/Radon.lean) treats a singleton on the small side of a Radon partition and how [Polygon](lean/V88/Polygon.lean) compares the pullback rate with the AAC compact-set supremum. The set may contain arbitrary interior points. There is no assertion about equality to an externally specified price. The next comparison should specify the arithmetic properties of the input functional.

## S · Prescribed witnesses and arithmetic estimates

Run `python3 -B diagnostics/carries88.py --all-pairs`. The full check has 24,193 cases and the routine check has 1,021. All arithmetic is exact. The ordered expansion independently enumerates signed words through length ten, checks a negative control for dropping the all-$B$ coefficient, and tests both the recovered entries and the precision. The other checks exercise denominators, both integral parts, simultaneous approximation in $\mathbb Q(\sqrt2)$ and a family of matrices with rank lost along different directions at two primes. They do not sample general tensor functionals.

Review [the dependency table](comparison.md) first. Check that the input to binary extraction really has a nonempty exterior, that every retained scalar is charged just once per ordered subset, that both rows in [carries](carries.md) use the same fixed height exponent, and that [reverse](reverse.md) takes a small price **after** the finite set of denominators has been fixed. The same global value must work for all arrays. The supremacy argument estimates every admissible local value before taking the supremum. The next local question is whether stabilization on the original positions suffices for the supremum over prices on the full plane.

## T · The arithmetic kernel

Inspect [regroup and precision](lean/V88/Collect.lean) together. The same array must be used for cost and divisibility. Check [PowerTest](lean/V88/Retention.lean), [Hypotheses](lean/V88/Covers.lean) and [Data](lean/V88/TwoError.lean) against [the guide](transfer.md). In particular $b$ is fixed before $n$ grows, though it may depend on the slack. The tests from §S exercise the finite identities. No new numerical calls or shortcuts are needed.

## U · Binary perimeter tests

Run `python3 -B diagnostics/perimeter88.py --all-pairs` for 5,208 cases. There are 332 routine cases. The full run checks 1,968 grid sizes with both orientations of the half-open bins, 240 squares of translates with repeated and extreme offsets and individual bit locations, and 3,000 rational rounding tests with varying extraction multiples. The movement test uses the larger taxicab distance. No general flat is evaluated.

For review, check the per-leg coverage of each core node, the difference between $\nu$ and $D=\nu T_0^2$, and the recovery coefficients in [perimeter §§3–5](perimeter.md). Bound the absolute sum before filling unused sites. Holding $T_0$ fixed before the input size grows avoids any need to bound the power furnished by geometric extraction. [Separation](separation.md) only needs one lower bound at $H$ and uses the same contraction for all upper bounds at $G$. No assumptions about arithmetic or equality of minimal witnesses enter that proof.

## V · What two labels impose

Run `python3 -B diagnostics/axes88.py --all-pairs`. The full check has 5,493 cases, the routine check 396. Exact arithmetic exercises both shifted cuts with a negative control for dropping the shift, alphabet extension by integral contractions, denominators cleared at prescribed precision, and a separate two-prime matrix check by Smith exponents. The matrix check uses a fixed width before adding labels. These tests do not access a general geometric functional.

Review [minorants §3](minorants.md) for uniform width on a finite set versus the smaller width forced by a direct sum. Check the order of the two limits in [anchors §2](anchors.md) and the passage to the residue field before applying mean width. In [the derivative](pinderivative.md) the two wires have **both** a growing radius and a growing alphabet, and they are repeated $m$ times. The loss of the original tensor uses its own height. Adding the height of the wires in (11) would weaken the test. The next local question is whether adding these labels changes any individual loss compared to the unlabelled regularization.

## W · Arithmetic comparison at a fixed geometry

The Lean entry points [iff_primes](lean/V88/PrimeTests.lean) and [iff_unpinned](lean/V88/Unpinned.lean) are two equivalences with the actual weighted condition. Check the fiber sum in [cap](lean/V88/Charges.lean), the positivity requirement for [restrict_local](lean/V88/LocalBounds.lean), and the algebra when choosing the mass coefficient in [family](lean/V88/PrimeFamily.lean). A maximum is taken only over the finite list of active indices at one prime. No assertion assigns one optimizer to all tensors.

In the hand argument [bidirectional §2](bidirectional.md), distinguish the unlabelled regularization from the whole-plane maximum subject to all wire equalities. Check the ramification factor in (3), the limit at zero of the price parameter in (7), the summed tuple coefficient in §5 and the external assumptions used to change the norm in §6. The next comparison is how far the modular condition alone takes a prescribed geometry.

## X · One rate and all rates

Run `python3 -B diagnostics/precision88.py --all-pairs` for 1,630 cases, or omit the option for 58. The full check includes 600 coordinate tests of the zero-one map compared to an independent polynomial coefficient calculation, 900 rational rounding tests, 120 sharp rank checks and ten checks approaching factor one. The arithmetic is exact. The last case tests the bound with $\alpha=0.98$. These calculations do not evaluate an unknown flat.

Check the order of quantifiers in [free §2](free.md). The good block is chosen after the demanded precision and slack, before the final length varies. The retained array needs to be integral before the discarded terms are charged. In [precision §2](precision.md), the label of size $2^k$ is included in the supply cost. Only the maps have to be zero-one. In [precisionlimit](precisionlimit.md), the additional small diagonal supplies the right entry values, and is included in the rank. The remaining question is whether every modular point, or at least every homogeneous modular flat, obeys the one-rate comparison.

## Y · Ordinary distance and arbitrary ideals

Run `python3 -B diagnostics/window88.py --all-pairs` for 1,618 cases (28 without the option). There are 250 computations in $\mathbb Q(\sqrt2)$ with separate selectors at infinity and over 7 and 2, 1,050 imaginary quadratic ideal rounding tests including nonprincipal ideals in $\mathbb Z[\sqrt{-5}]$, 198 arbitrary modulus checks and 120 split-prime normalization checks. Arithmetic is exact. The controls include the wrong choice of embedding and the wrong local weight. They test scalar and vector operations without access to an unknown spectral point.

Review the direction of the fractional-ideal exponents in [window §3](window.md) and the use of **one** common scalar at the infinite embeddings. For [idealtest §2](idealtest.md), the log size $s$ may grow arbitrarily slowly compared with the modulus. The improved upper bound uses the size of the larger tensor, by working on their difference. For [realperimeter](realperimeter.md) the slack in the earlier construction is needed before rounding. A next question is whether ordinary stability on these formats follows from the modular preorder or from intrinsic geometric laws.

## Z · Individual prices and place mixtures

Run `python3 -B diagnostics/orbit88.py --all-pairs` for 1,740 exact checks (48 routinely). The checks cover 940 ordered subgroup pairs of the permutation groups on two, three and four letters, including 743 with multiple orbits, plus 800 Gaussian trace tests at a split prime. These check the orbit and valuation calculations, without constructing a new geometry.

In [localorbit](localorbit.md) review the scope of the zero-seminorm extension separately from the global bound, then check the common substitution in the maximum argument. In [fieldlaws](fieldlaws.md) inspect the almost sure qualification, the two distinct uses of the trace, the order $m$ then $R$ in §4 and the scalar weight deduction in §5. In [orbitmass](orbitmass.md) the entropy is that of a finite label. The next question is whether the same **prescribed** laws can also be retained while adding the archimedean ones.

## AA · Completion at the prescribed laws

Run `python3 -B diagnostics/laws88.py --all-pairs` for 1,484 cases (23 routinely). These cover 192 conditional shift tables including inconsistent repeated letters, 32 controls against reusing a shift, 60 checks of the grouping of words and 1,200 samplewise truncation calculations. Every count and comparison is exact. A sample with loss 0 and a sample with loss 10 at equal weight give mean truncated loss $3/2$ at cap 3. Capping the mean would give 3 and would overstate what the calculation proves.

Review [completion §4](completion.md) for what is held fixed in the minimax step. In [keptlaws §§3–5](keptlaws.md) the shifted labels use new randomness per original copy, the exterior absolute sum costs the square root of the number of exterior entries, and all extraction errors go to zero at fixed spatial dilation before the samplewise cap is removed. In [lawtower §§3–4](lawtower.md) take powers of the **one** trace tensor to bound its residual. The retained labels survive only on the true tensor. The remaining major dependencies are the external binary extraction and local selection arguments. A direct derivation of the labelled criterion from arbitrary number-field absolute-sum laws would remove the rational starting point.

## AB · All conjugates at once

Run `python3 -B diagnostics/conjugates88.py --all-pairs` for 460 cases (nine routinely). These use $\mathbb Q(i,\sqrt2)$ with two complex places. The 360 stacks enumerate all signed survival outcomes with exact probabilities and compare the normalized second moment at both embeddings against an independent trace formula. In the 100 controls, $1+b\sqrt2$ and $1$ prefer opposite relative signs at the two places. Separate optimal signs could not be used for a single field array.

Review the use of the any-field geometric theorem in [extractionfield §3](extractionfield.md) and check that all masks sent to the signed stage are binary. In [numberlaws §3](numberlaws.md) normalization is performed on the vectors for the second-moment proof alone. A next issue is whether even the new archimedean distributions are determined once all finite marginals are fixed, or only constrained by inequalities.

## AC · Keep the archimedean laws too

Run `python3 -B diagnostics/arch88.py --all-pairs` for 1,824 cases (30 routinely). They cover 500 exact complex operator tests with real trace tags, 1,024 two-value recoveries, 200 choices of scalars at split real embeddings and 100 examples distinguishing Euclidean coefficient norm from operator norm. These checks do not evaluate an unknown archimedean price.

Review the selection on each finite site set in [complexlift §2](complexlift.md), then the two-evaluation formula. In [archoperation §4](archoperation.md) the tags at input sites also belong to the output, and a real operation on a complex input needs the extension property proved in complexlift. In [allplaces §2](allplaces.md), the almost sure conclusion uses a countable dense list and the movement bound. For the next comparison one can ask how much of a law is visible if only expectations on all tensors are given.
