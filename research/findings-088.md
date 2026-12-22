# V88 · What can we measure without an extra copy?

Continuation of [V87](findings-087.md) from [its exact tip](https://github.com/WillyNilsson/AstrasMathematicalUniversality/commit/eb9aaa492c6357fb6b92090fd48bb9f7064f1e00). This is one research round with incremental checkpoints. The question is whether agreement between two arithmetic constructions extends beyond a convenient example. [Checks and handoff](v88/checks.md) · [Lean replay](v88/lean/README.md). No priority claim.

For the foundational comparison, start with [what can actually be shared](v88/synthesis.md). Sections P–AC develop the common geometry, arithmetic estimates and probability laws.

## A · What one triangle can hide

Imagine six cards, one for each ordered pair of different colors out of three. Keep a complete card at the origin. One observer sees the first color and the other sees the second. V87 priced this experiment with an **extra translated copy** arranged so that two reports meet and identify the whole card.

One can now make the two V87 formulas agree using a single placement with coefficient one. This works even if the measuring circle has flat sides. What is more surprising is that **one linear change of coordinates can match four chosen directions in any normed plane**. Five can expose the difference. [The proof and a test using only two cards at a time](v88/directions.md) separate a fact about triangles from a property of the tensor rules.

## B · The six cards with both observers in their original positions

For unit distances from the center and a right angle, V87 had a lower bound of $2.0784665967$ and an upper bound of $2.1972245773$, rounded here for comparison. Smaller is better for the upper bound. The units are natural logarithms.

Take a temporary copy of the complete card a distance of about $0.13207$ toward the middle of the two observers. The two colors can now travel part of the way together. Erase the temporary copy. This costs at most **2.191441929**, with a [Lean certificate](v88/lean/V88/Six.lean) for the original OpenAI price at the trivial absolute value. [The optimization](v88/relay.md) shows that the best value from this construction, even with arbitrarily many complete helpers, is $2.191441927389\ldots$.

The lower bound and the optimized upper bound play different roles. Neither proves equality for the original price. The next test is to send a partial linear description in place of a complete card.

## C · A common geometry forced by the tensor rules

[AAC and OpenAI meet in a single proof](v88/rigidity.md). Think of two wires crossing. A construction in OpenAI's paper lets us express the two wires as a sum of two different routings, using integers. We checked that AAC's rules allow every local operation required by this construction. The cost cannot get cheaper in both routings by more than the charge for adding the terms. In the large-copy limit, that constraint forces the **parallelogram law** on the given AAC plane.

For the normalization used in AAC's arithmetic construction the squared length of $(x,y)$ is therefore exactly $2x^2+y^2$. The one map $(s,r)\mapsto(s/\sqrt2,r)$ works everywhere. This explains why the previous successful calibration on three distances can be strengthened, despite the freedom seen for general norms in A.

* [The joint audit](v88/lean/Audit88.lean) covers the passage from the actual ring-valued AAC definitions through the shifted crossing to this exact metric and its use on the two experiments.
* [The hand argument in §§4–5](v88/rigidity.md) gives a geometric tensor functional in the sense of the OpenAI ERH manuscript on **all** placed tensors over the number field. This is a construction of one compatible price. Two prices satisfying the same axioms could still differ, including on the original six cards.

## D · A different representation beats the complete-copy optimum

[Give each color two coordinates](v88/linear.md). The three possibilities are $(1,0)$, $(0,1)$ and $(1,1)$. Two colors coincide exactly when the determinant vanishes. This lets a temporary site test many shifted versions of the question. A [deterministic choice of shifts](v88/group.md) keeps the same large set of successful differences in every test. We can count the recovered label separately, even though neither observer starts out knowing it.

A sparse expansion lets the vector travel the last part more cheaply. The resulting hand bound for the original six cards is **strictly below $2.1914419$**. The gain over the complete-copy optimum exceeds $0.00000003$. Its significance is that the entire construction in B can be beaten. It barely narrows the numerical interval. The tests and the numerical implication are checked in Lean. The conversion and cost argument are by hand.

[Three limitations](v88/limits.md) help decide where to look next. Even an optimal list of the specified product vectors would improve the tiny saving by less than a factor of two for this corner. A more promising route would allow cancellation across different input words, or seek a lower bound that detects the lack of a shared reversible operation.

## E · Two descriptions of the same comparison test

This is the strongest connection so far to the original question. Take two tensors and ask whether enough copies of one can supply copies of the other at negligible extra cost. The [OpenAI elliptic-curve manuscript, p. 132](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf#page=132) allows two kinds of error. One is tiny at all the ordinary embeddings. The other is divisible by a very large power of two. AAC uses integer tests of bounded size.

[The hand proof](v88/modular.md) gives an equivalence on integral arrays over number fields. In the AAC comparison, include a fallback copy of the target at **any fixed positive cost**. It handles tests too large for the chosen accuracy. Once that detail is included the comparisons agree, and the same ordinary spectral prices pass both tests after normalization. The choice of two in the approximation is inessential. Three, five or any other fixed integer radix at least two give the same order.

[The bounded-block version](v88/blocks.md) also agrees. A related blocking argument appears on pp. 151–153 of the elliptic-curve paper. Here the proof uses two transference theorems from the AAC library. [A Lean certificate](v88/certificate.md) covers the finite step from individual integer tests through products to simultaneous approximation, including the final rounding. It allows blocks of unequal difficulty. The number-field and asymptotic reductions are hand proofs.

This goes beyond comparing numerical predictions on a handful of tensors. Agreement on which prices are allowed still leaves room for more than one price. In particular it does not yet settle the original six-card price or establish that the full arithmetic arguments in the two projects coincide.

## F · A sharp way for hidden information to reappear

[In a small integer model](v88/slopes.md), give twenty blocks the same target $(0,1)$ and the same cheap vector $(10,1)$. Require a test to vanish even when any nine blocks are replaced by arbitrary inputs. The smallest integer test that still detects the target needs a coefficient of size **10 billion**.

Swap the two coordinates of the cheap vector in just half the blocks, leaving the target fixed. Every individual block has the same minimum test size as before. The joint test now needs only **ones, minus ones and zeros**.

Lean proves the two exact formulas for the indicated ranges. [An independent search](../diagnostics/slopes88.py) also catches a false extension of one of them. The example explains why E has to control the way blocks are combined. It concerns a finite family of generators and does not change the asymptotic comparison in E.

## G · Which choices survive a change of coefficients?

[At a prime](v88/finite.md), the AAC local witnesses and the finite-place prices allowed by the OpenAI comparison give the same set of prices on ordinary arrays, under the same global calibration. This correspondence is a hand proof. Lean checks the central step that converts the tests to exact linear combinations with bounded coefficients. It also checks the extension and restriction criterion on the AAC side. [A hand argument](v88/characters.md) selects one greatest lift to formal real powers by varying unit coefficients. It does not show uniqueness on every tensor.

[For the original six cards](v88/visible.md), all lifts of a **fixed** price agree, even with arbitrary coefficients of prescribed sizes. The origin knows the whole card. It can select repeated trials by how often each card appeared. The result extends to products of factors readable at different sites. Lean checks both the general argument and its application to the actual six-card layout. Changing one sign in an array without a full label can change the price.

[Globally](v88/ground.md), Lean checks that enlarging the number field preserves and reflects AAC comparisons. It also proves that a prescribed minimal witness extends to a minimal witness with the same norm and every old value unchanged. These results rule out two possible sources of disagreement. They do not prove a unique starting price on constants or identify the probability laws selected by the two constructions.

## H · Combining a step from each proof

This round gives a concrete test of the idea behind the project. OpenAI's elliptic-curve manuscript uses [random signed binary digits on pp. 153–154](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf#page=153). AAC proves a geometric copying theorem with a charge for the sum of coefficient sizes. Can the two steps be used together?

[The proposed hand proof](v88/square.md) uses [signed maps](v88/digits.md) to control the sum of **squares**. At a critical point the cost of restoring all the allowed tests is proportional to the logarithm of the input dimension. The word construction in the AAC proof makes that cost disappear. A visible label then pays half the old copying charge.

[The consequence](v88/combined.md) is a single choice of probability laws at the primes satisfying the usual Frobenius estimate and a sharper bound on the same measurements. The table shows upper bounds for the sum of losses on the six cards at a right angle, divided by the common scale. Each uses the **original** placement as its test.

| Calculation | Bound, rounded up |
|---|---:|
| Unrestricted Frobenius estimate | 0.895880 |
| [Original AAC coefficient sum and directional copying](v88/arithmetic.md) | 0.591639 |
| [Squared coefficients and directional copying](v88/combined.md) | 0.295820 |
| Same proof in at least one orientation, common to all scales | 0.181924 |

These differences across primes are a separate quantity from the price in B. The sharper result assumes a minimal starting witness. [The original-mass argument](v88/operator.md) needs only homogeneity and the original Liouville property. The new chain of deductions merits independent review. It is not a verified theorem in the registry.

## I · How much of that comparison has been machine checked?

[The finite theorem](v88/lean/V88/FiniteImage.lean) works on the AAC tensors themselves. Take any specified finite output with a common finite set of active sites for the input and output. If the local comparisons hold and the displayed size and loss conditions in [digits §5](v88/digits.md) hold, we get the global test at half the charge per log unit of the sum of squares. One list works for every linear form. The last step recovers **exactly zero**, so large digit multipliers cannot spoil the estimate.

The proof covers repeated samples, arbitrary number fields, every embedding simultaneously, all combinations of digits and the final remainder. The result still pays for output size. The proposed full comparison in H also needs uniform output restoration, asymptotic composition and spreading. Those steps are outside this finite theorem.

## J · Back to the original six cards

We now know a sharp limitation of one approach to the extra copy. Imagine a row of experiments. At each step two observers see overlapping parts of consecutive records. Can they write a new record while passing an independent state along the row? We allow them to take **linear combinations**, including cancellations. Require the exact rule in [states §1](v88/states.md) at every input and an invertible update for each required output.

| Fraction of target pairs we require | Maximum dimension passed by a step |
|---|---:|
| All pairs | $3^n$ |
| More than $3/4$, meeting every column | $3^n$ |
| Exactly $3/4$, meeting every column, $n\ge3$ | $2\cdot3^n$ over the choice of targets |

The full label has dimension $6^n$. [The boundary example](v88/boundary.md) gives explicit permutations where the maximum jumps. [The proof](v88/puncture.md) also controls entire missing columns. [A different bound](v88/deficit.md) allows arbitrary target deletions and counts how often cancellation can replace an ordinary local output.

On the construction side, [the strict improvement over a complete helper](v88/relations.md) extends to regular relations beyond the six cards. It applies when a minimizing helper is away from the origin, the two positions are independent, and both degrees are at least two in an incomplete relation. These are hand proofs with [finite checks](v88/checks.md). The obstruction concerns a single step with a prescribed state space. A longer transformation that needs cancellation only at its **end** might do better.

## K · Does a whole chain get around the one-step obstruction?

[For the exact full label, no](v88/chain.md). Only the **final** state has to be recoverable. Observers at the same site can combine their inputs however they like. A single cut would have to contain two nested spaces. One forces any two active row and column labels to be compatible, while the other forces at least $2^n$ of each. The six pairs have no such rectangle. The argument also covers algebraic limits in this fixed format. For unitary updates the operator error is at least $0.3535$ for one copy, with a lower bound tending to $1/\sqrt2$.

[With a smaller final record](v88/paths.md) the information argument handles ordinary symbols and sparse superpositions, provided reports for different steps are produced separately. If the fraction of target words falls only subexponentially, long chains with small lists still pass at most $3^n$ states up to subexponential factors. Passing nearly $6^n$ states at full rate would require the product of the two observer list sizes to have geometric mean at least $(1.23677-o(1))^n$.

These are hand proofs with [finite checks](v88/checks.md). The principal gap is a method that sacrifices a small fraction of the **rate**, uses dense linear operations and can jointly process neighboring reports. Ruling out an exact transformation alone is insufficient to separate asymptotic prices.

## L · Exact recovery on every regular graph

[Every column must have a full set of twins](v88/twins.md). In a regular graph, exact recovery in K works for some choice of updates precisely when the allowed pairs split into complete square blocks. One square in a graph that also contains the six-pair component is insufficient.

[Lean checks the obstruction](v88/lean/V88/Tail.lean) for the six pairs in every positive power over every field, including sums over arbitrary hidden labels. It also checks the [positive example](v88/lean/V88/Squares.lean) in block coordinates. Reindexing the physical graph, iterating the permutations and the claims about limits in K are hand arguments. The proof isolates the exact obstacle for a smaller initial space. We may no longer be able to select a single input by choosing a test at the endpoint.

## M · Can three links reach the lower price directly?

[The cost of connecting the three original sites in pairs](v88/links.md) would equal the lower price if all three dimension constraints could be met at once. Allow an extra common label as well. We get a sharp tradeoff between cost and how many symbols each observer can output, **when testing only assignments of pairs to slots**.

* At one symbol per input the best assignment cost is between $2.177862$ and $2.177864$.
* To reach the lower cost $2.078466\ldots$, the product of the two list sizes must grow with base at least $1.109059$. The assignment test allows base $1.109060$. The lower bound survives arbitrary changes of the two output bases.

[An explicit counterexample](v88/spare.md) separates that test from actual linear maps. For two copies we can assign all 36 edges to distinct slots with three channels. Even fully dense linear maps need at least four there. A rank calculation controls extra slots too. For some balanced parameters it forces at least $(1-o(1))4^n/4$ extra slots. That is still a vanishing fraction of $6^n$. Neither calculation moves the general price interval. The results are hand proofs with [finite checks](v88/checks.md).

## N · Allowing dense maps and limits

[The observer test](v88/observer.md) gives an exact answer in one setting. At a right angle, if **either** observer has exactly the input dimension it needs, sending the reports separately is optimal among the three links with an optional common label. The center and the other observer can have any size. The proof combines simultaneous vanishing of tests with Brakensiek's 2017 graph expansion result. His sharper formula gives $10/7$ as the exact symmetric threshold of the limiting neighborhood test.

[The center test](v88/slabs.md) gives a different obstruction. When the ratio of center size to the minimum tends to one, the product of the two observer dimensions has to be at least $(4-o(1))$ times the product of their minima. Both tests apply to limits of dense linear maps in the given formats.

The main mathematical step in the center test is useful beyond the price problem. For a matrix supported on pairs of ternary words differing at every letter, what is the number of free parameters if we cap the rank at $s$? For $s=o(3^n)$, keeping just $s$ rows gives the right answer to leading order, $s\,2^n$. The [rank inequality](v88/slabs.md) behind the upper bound works for every alphabet size. These are hand arguments with [finite checks](v88/checks.md). Constant factors in dimension vanish in the price per copy.

## O · The grouped rank theorem in Lean

[Slab.rank_sum](v88/lean/V88/RankSum.lean) checks the finite matrix inequality in N over arbitrary fields. Color the rows and columns by words of length $n$ on $l\ge2$ letters, allowing repetitions. Require a zero whenever the words agree anywhere. Group rows by their words and sum the group ranks, then do the same for columns. The total is at most $((l-1)^n+1)$ times the whole rank, with equality possible.

[The formal proof](v88/ranks.md) uses kernels of ordinary column evaluations in a single space. That also handles pairs of groups whose interaction loses rank. The algebraic dimension and limit arguments of N are separate hand proofs.

## P · A sharper arithmetic comparison from the same six pairs

[The spread shape has an exact geometric interpretation](v88/inradius.md). Put the entropy of what each site knows on the angles from which that site is visible. This determines a curve. Its largest inscribed disk gives the sharp guaranteed credit in the multilinear estimate. A segment or a triangle realizes the worst case among all shapes. On [two equally distant reports](v88/exponent.md) the sharp right-angle power is $2.34314575\ldots$ for the original method, or twice that with squared entries. Testing just opposite vertices of a hexagon misses a counterexample.

[Move the observers separately](v88/movable.md) and there is a second source of credit. For the six equally likely cards, let $\Delta$ be the amount by which their original right-angle price exceeds $2.0784665967\ldots$, using the exact lower endpoint in [the proof](v88/sixloss.md). Under the squared comparison we can choose simultaneous laws with
$$
 \text{total finite-place loss}<\lambda(0.282209-0.17186\,\Delta).
$$
The earlier bound for an arbitrary fixed orientation was $0.2958191\,\lambda$. If the lower endpoint is attained exactly the new argument gives less than $0.249081\,\lambda$. For the original mass the corresponding bounds are twice as large. These are hand arguments with [numerical certificates and tests](v88/checks.md). The loss could still be zero. The price interval itself is unchanged by these estimates.

## Q · A general passage between the definitions in Lean

[The joint proof](v88/price.md) now constructs an OpenAI `Price` directly from any AAC functional on a nonempty site set, at the widths assigned by that functional. This works over any domain and fraction field with compatible nonarchimedean absolute value, including the ring of integers inside a number field. It handles arbitrary allowed kernels, disjoint blocks, empty formats and width zero. It checks the value on all finite layouts.

This is a one-way construction. It neither identifies arbitrary independent choices nor decides the original six-card price. For the plane there is still a geometric step between this result and the exact `ColdPrice` type.

## R · The full plane construction in Lean

[One AAC functional gives an actual OpenAI ColdPrice](v88/cold.md). Start with a homogeneous curved AAC geodesic functional over the integers of a number field. Use the same linear map for all sites. The new proof checks the OpenAI Gaussian width for every nonempty finite configuration, homogeneity for arbitrary field coefficients, and the evaluation formula with any common denominator. The reduction from finite sets to triangles uses Radon's theorem.

This preserves the starting choice throughout the construction. It does not show that independently obtained witnesses agree, or that a given arithmetic theorem uses this choice. Those are different tests.

## S · Which arithmetic statements survive with one prescribed witness?

[The comparison and references](v88/comparison.md) separate the two AAC editions, Eto v2, Gehring, Rodgers and the OpenAI papers. For a fixed rational homogeneous flat, the original absolute-sum congruence estimate implies the Frobenius estimate [by signed extraction](v88/extraction.md), subject to the geometric theorem cited there. Conversely, [the OpenAI finite-place supremum inequality](v88/reverse.md) already gives a simultaneous residual inequality on its own field, directly. The same proof with absolute sums starts from [arithmetic](v88/arithmetic.md). These are hand arguments. The source theorems already allow a shared rational witness. The point here is which implications apply to **each prescribed choice**.

[Collecting equal ordered products](v88/retention.md) improves the one-prime bound to $2^\delta\le1+2u$ and gives a simultaneous bound. [Two integral arrays](v88/carries.md) show that the prime-2 absolute-sum hypothesis alone gives modular monotonicity at its placement, even without homogeneity. The proof with real size control also covers the real error in the square, conditional on Eto's exact result. See the [checks and review notes](v88/checks.md). We have no proof yet that geometric laws or modular monotonicity alone give these arithmetic estimates.

## T · The single-prime implication in Lean

[Six modules](v88/transfer.md) check the exact integer expansion, the sharper retention coefficient and a two-error monotonicity theorem under explicit normalized cost laws. In particular with total exponents $h,c$, cleared principal term $A$ and integral high error $2^c Z$, the two small arrays are $2^h(S-2^cZ)-A$ and $2^{h+c}Z+A$. Their sum recovers $2^h S$. The translation from the published tensor tests to the input of this formal theorem is by hand. This does not yet verify the geometric extraction argument.

## U · A common testing ground for the two questions

[Use $N=4m$ equally spaced binary sites on the boundary of the unit square](v88/perimeter.md). Take integral $X,B$ with $0<\|X\|_1\le 2^{N-1}$, $\|B\|_\infty\le 2^{N^2}$ and $X\equiv B\bmod 2^N$. For a fixed homogeneous rational flat, the maximum total price loss either stays below $2\log(3N/\log 2)$ or exceeds $\varepsilon N$ for all sufficiently large $N$ of this form. Subject to the cited extraction input, the first behavior is equivalent to passing the fixed-prime test on every placement. The argument compresses a square of translated copies onto its boundary.

[Use the same $X$ to compare two choices of global geometry](v88/separation.md). If they differ on any rational array their maximum absolute difference on these perimeter tests grows at least linearly. This is separate from the congruence test. Both results are hand arguments with an external geometric dependency. [The finite tests](v88/checks.md) check the packing and rounding. The maxima remain unknown for a general flat.

## V · Two wires and the actual local supremum

Start with the same global $H$ throughout. [The fixed-position decomposition](v88/minorants.md) maximizes over additive functions whose prices of shared labels can fall short. [Two independent crossing wires](v88/anchors.md) suffice to impose all the required prices everywhere on the plane. At a nontrivial finite place the existence of even one local price is equivalent to exact retention of the value of those two wires under every change of lift modulo the prime. This is the local version of Eto's square condition.

Keeping the two wires in the test gives [an exact formula for the arithmetic loss](v88/pinderivative.md). At each size use a finite list of integral congruences, with a bound on the sizes of their coefficients. The sum of the best savings at each prime converges to the full loss in the small-parameter limit of the OpenAI supremum. Bounding that sum by the usual height is equivalent to the product inequality on the given field. This is a hand theorem using the geometric inputs specified in the notes. It concerns a fixed choice of $H$ and does not provide an algorithm to evaluate $H$.

## W · The full AAC arithmetic condition on one field

[Two equivalences in Lean](v88/groundtests.md) reduce `ObeysLiouville` in the pinned Sernau–Claude source to the ring of integers itself, using **one valuation per distinct prime**. The rates can be different. The reduction needs neither minimality nor homogeneity, and handles valuations with a kernel on the auxiliary algebra. The second version tests ordinary local functionals with no equality constraints on wires.

[The comparison in both directions](v88/bidirectional.md) is a hand theorem. Fix a homogeneous geometry over one number field. The absolute-sum product estimates before and after requiring the exact wire prices are equivalent as systems of inequalities on every input. Both are equivalent to the full weighted AAC condition. The OpenAI Frobenius comparison implies the latter even with the smaller archimedean norm in every weighted test. The individual local supremum and the unlabelled decomposition may still differ.

## X · Which precision is required?

[Height-free divisibility implies the two-error comparison](v88/free.md). One good subsequence of rates tending to infinity is enough. Fix a single block after choosing the desired rates, pay for the exceptional copies and round only at the end. Consequently (Mod) implies Eto's height-free modularity condition.

[For one prescribed spectral point](v88/precision.md), the full absolute-sum or Frobenius congruence estimate at a placement is equivalent to a comparison at **one** precision, the first integer rate above the log-base-two size of the target. Testing a single zero-one image at every power suffices, with a supply fixed before the power varies. No general upgrade from that one precision to all precisions is established. [Primitive diagonal matrices](v88/precisionlimit.md) prove that lowering the threshold by any fixed fraction would lose even matrix rank.

## Y · A test by ordinary distance, or one large prime at a time

[The distance criterion](v88/window.md) keeps the number field and price fixed. Start with a nonzero integral tensor, perturb it by less than a fixed amount in **all** infinite embeddings and bound the log size by $s$. If the product inequality holds, the log value can fall by at most $O(\log s)$. A failure produces drops of order $s$ for every sufficiently large $s$, even with a cap on denominators. The proof uses a single scalar to balance the errors, with no passage to a new field.

[One arbitrary large residue ring at each size suffices](v88/idealtest.md). The moduli can be distinct primes to the first power. For powers of one specified ideal there is also a single-rate comparison by zero-one maps. A split Gaussian prime shows the necessity of the correct degree factor.

[On the regular binary square perimeter](v88/realperimeter.md), a total absolute perturbation at most $1/4$ suffices, with a linear bit bound on a common denominator. Equivalently use any integer modulus at least $2^N$ at size $N$. The perimeter conclusion uses the earlier external extraction theorem. These are hand reductions. The unresolved issue is why a general homogeneous geometry should be stable on this growing family.

## Z · What a local price remembers after a change of fields

[An individual finite-place price](v88/localorbit.md) extends over a finite Galois field at a specified place, before imposing a global majorant. The ambiguity is exactly one substitution fixing that place. Its slope as the positions expand gives an exact compatibility test with a prescribed geometric extension.

[An entire given family of finite-place laws](v88/fieldlaws.md) satisfying the expected product comparison lifts to a unique family invariant under the stabilizer of the chosen geometry. Restricting with the relative local weights returns the original laws. The arithmetic inequality itself forces the weights. This does not identify independent choices of laws.

[At completely split primes](v88/orbitmass.md) a sample detects a uniformly distributed choice among the conjugate geometries. Thus determinism away from finitely many places would force uniqueness of extension of the global geometry. This is a conditional obstruction. We have no example with several conjugate geometries. These are hand proofs using the local change of coefficients and the trace mechanism.

## AA · Keep the finite laws while adding the infinite places

[The exact completion criterion](v88/completion.md) tests the residual at infinity with the shared labels retained and the original finite laws evaluated at large spatial dilations. It uses the uniform operation comparison and the direct-sum gain on labels.

[For rational coefficients](v88/keptlaws.md), the expected absolute-sum estimate already suffices. The laws satisfying it can be fixed **before** the Frobenius estimate and the archimedean prices are constructed. The signed extraction must be used on one true product, with losses truncated separately for each sample. This is a hand theorem conditional on the cited geometric extraction and selection inputs.

[Through the whole tower of fields](v88/lawtower.md), the original finite laws and a chosen global geometric extension can be kept simultaneously. This is a statement about compatible choices. It supplies no equality between independently chosen global functionals, and does not prove that all homogeneous geometries satisfy the arithmetic estimates.

## AB · Begin with laws chosen on any number field

[The extraction proof over a number field](v88/extractionfield.md) checks which steps of the rational argument use coefficients. OpenAI's any-field geometric extension supplies the needed distance estimate. Interpolation works at rational nodes inside the number field.

[The same finite distributions can be retained](v88/numberlaws.md) even when specified on the original number field before any Galois averaging. The argument chooses one signed contraction for all substitutions and all embeddings simultaneously. Under the cited hand dependencies, the families satisfying the expected absolute-sum estimate, those satisfying the expected Frobenius estimate and the finite marginals of simultaneous comparisons form the same class. This concerns a fixed geometry and a prescribed rate. Individual pointwise suprema need separate treatment.

## AC · Start with a complete law, including real and complex places

[Each individual real price has a complex extension, unique up to conjugation](v88/complexlift.md). Two real evaluations recover the pair of possible complex values. There is only one possible exchange of the pair on all inputs together.

[Uniform operation bounds survive the field extension](v88/archoperation.md) for a calibrated price with a matching geometric extension. A matrix and its list of entries have different norms at infinity. Putting the trace indices on the output keeps the operator norm in the calculation.

[Given a complete comparison on one field](v88/allplaces.md) and a specified geometric extension, the comparison has exactly one extension with the required symmetry and restriction by local-degree mixtures. This time even the original archimedean distributions are fixed. These hand results do not assert that the missing archimedean laws in AA are uniquely determined by finite ones.

## AD · Can one global number per tensor identify the whole choice?

[The arithmetic margin](v88/reconstruction.md) on all integral tensors determines the rate, geometry and every local law of a complete comparison on a given number field. Even yes-or-no comparisons against the shared bit suffice. Multiplying one block by a prime cancels all contributions except infinity and the places over that prime. This uses the direct-sum rules and the product inequality. It does not follow from matching the underlying restriction preorders.

[The finite estimates](v88/response.md) recover a first moment or test a whole joint event. The latter handles exact ties and has bounded amplification of errors in two margin values at fixed place and rate. The cost is unbounded test size. These hand results are separate from the [exact diagonal checks](../diagnostics/response88.py). No identity of independently chosen witnesses follows without the matching data.

Review handoff. Check the treatment of dummy sites, whether the same sample is used across a product, the two signs at the infinite places and the order in which the approximating scalar and the multiplicities are chosen. The full separate V87–V88 runner with the 19 selected upstream checkpoints completed through the 97 V88 modules at the earlier Lean checkpoint. It does not formalize AD.

## AE · When can different winners be replaced by one choice?

[Changing a coefficient by a large product of primes and its reciprocal](v88/expose.md) tests opposite errors in a proposed geometric value. The combined loss is a binary relative entropy. The best **whole margins** determine which global geometries are available and the best answer conditional on each one, even if the maximizing comparison changes with every tensor.

[For a compact family closed under mixing within each fixed geometry](v88/order.md), if every tensor has a competitor matching or improving a given witness, one competitor does so simultaneously. It has the same geometry and dominates expected values at every place. A dominating comparison can differ from the original one.

[Independent local suprema](v88/saturation.md) require a further step. The best feasible margin on a tensor is the infimum of the raw optimum on a power times an auxiliary tensor divided by the exponent. The gap is unchanged by the improvement of the finite-place budget from absolute sum to Frobenius under the hypotheses of [numberlaws](v88/numberlaws.md). This uses the preservation of the specified finite distributions.

Review handoff. The [Lean proof](v88/lean/V88/Saturation.lean) checks the general threshold theorem, including integer multiplicities, ordered products, compact selection and arbitrary finite truncations. The [other compact argument](v88/lean/V88/Fiber.lean) takes the tests as input. The geometric realization and arithmetic applications are hand proofs. The [exact small controls](../diagnostics/envelope88.py) test the obstruction to simultaneous optimization in free monoids. A strict defect on actual tensor prices remains open.

## AF · Three bits on the entire binary square congruence class

[The result](v88/binarydual.md) addresses a concrete test where the geometric and arithmetic theories have different known guarantees in Eto v2. Two independent crossing wires have value four bits. The modular theorem already gives four on every integral lift modulo two. For a general rational preflat the rank argument gives $2\sqrt2$. The hand proof here gives **at least three bits on every binary lift**, including $W'_2$. One bit is still missing. No modularity assumption on the price is used.

[The geometric idea](v88/transverse.md) is to move two terminals very far away, subtract the vertical wire cost and keep track of the other direction. The entries of a sequence of auxiliary operators have common invariant subspaces. Their dimensions force a concavity inequality. [An explicit second proof](v88/fusion.md) works with binary forms for the special example.

Review handoff. [The exact boundary of the Lean proof](v88/fusionchecks.md) lists the five price estimates still derived by hand and the [65,658 finite controls](../diagnostics/fusion88.py). Check the horizontal contraction order, the shared vertical label before reordering, and taking the distance limit at fixed degree. The key next question is which extra constraint on these operators could force more than the nonnegative concave recurrence.

## AG · A stronger square test by changing the direction

[The oblique estimate](v88/oblique.md) gives **at least $1+\sqrt5$ bits** on every binary lift. For every fixed larger alphabet it gives a strict improvement over the single-cut guarantee. The improvement shrinks with the alphabet. The proof picks up the part of the horizontal cost still visible in the distant cut by changing the direction of that cut.

[One operator construction](v88/tower.md) uses words avoiding one adjacent pair. [Another](v88/obliquechecks.md) builds consecutive spaces directly, with injective maps for appending any letter. The [conditional Lean conclusion](v88/lean/V88/TowerBound.lean) now starts at the integer array and uses the resulting dimensions. Turning preflat operations into the five price estimates remains a hand argument. The separate [15,487 exact controls](../diagnostics/oblique88.py) include checks of the common relation on ternary vertical spaces.

Review handoff. Check the signs in the two movements and the cost of copying a vertical label to both horizontal terminals. The scalar recurrence has a sharp equality example, with no known realizing preflat. To reach the full four bits we need another constraint beyond that recurrence.

## AH · One chosen geometry through two errors and all correlations

[The estimate](v88/individual.md) takes a prescribed **modular** flat over a number field, including one which need not be minimal or homogeneous. It gives the planar two-error inequality for that very flat, for signed abelian codes. [OpenAI ATG Theorem 8.1](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=27) treats a supremum and shared labels. It also treats other dimensions. The proof here uses [an AAC minimum below the given price](v88/boundaryprice.md) on the boundary of [a network of codes and dual checks](v88/dualgrid.md). Base-$p$ digits can pass both ways at a port. A fixed reversal works for every direction. [The error calculation](v88/tilebound.md) gives an optimal cutoff on a simple orthogonal family.

[The correlation consequence](v88/cosine.md) holds simultaneously at this one geometry for all unsigned abelian code targets, at each embedding. One can choose an ordinary complex extension passing all tests on complex inputs as well. This gives a point mass for the planar version of ATG Corollary 8.4 with these choices. It does not show that every ordinary complex extension works.

Review handoff. [The proof boundary](v88/portchecks.md) gives the Lean components and 5,290 exact controls. Recheck the schedule when a port sends and receives, use of the same masks on every expansion term, and the difference between average log error and its positive part. The natural next question is how much survives when the label code is replaced by a quantum superposition with phases.

## AI · An optimal comparison agrees on all abelian codes

[The pointwise result](v88/codeagreement.md) is a hand theorem about a full number-field comparison. Every finite price in its support gives the ordinary geometric value on each unsigned abelian code. At any one real or complex place we can improve or preserve **every expected price** and attain the upper bounds on all such codes, while retaining every other law. Hence every comparison maximal in this sense has the stated values on all these codes, throughout the support.

[The proof](v88/codeproduct.md) leaves an arbitrary tensor attached to each tile, and uses the product inequality on a small signed boundary to isolate even one infinite place. [The choice of law](v88/codechoice.md) uses compact selection. Arbitrary root phases on a code give a lower bound in expectation, with pointwise equality when the geometric upper bound matches. The complex phase extension for maximal choices also uses the earlier equivariant field-extension theorem.

Review handoff. [The conditional Lean implication and 20,443 checks](v88/capchecks.md) separate the abstract steps from the geometric input. The first limit enlarges the tensor power at a fixed box. The construction might change one infinite-place law. It leaves open whether every original infinite law already attains the upper bounds.

## AJ · A phase interaction and a prime

[The conversion](v88/catalyst.md) gives a reversible identity on stabilizer states. For binary alphabets three copies can become one returned copy and one unsigned code state. Nine copies suffice in general, returning one and producing four code states. The previously known entropy relation is credited there. [Cancellation](v88/stabilizer.md) gives the common geometric value, exact infinite prices when the code is saturated, and a single-geometry correlation estimate.

[The finite-place test](v88/primegap.md) detects strict loss at every positive dilation exactly when a line separates two words in the primary code whose phases interact. At a place where a dominated geometry is available this yields the minimum over integral lifts, attained by erasing the corresponding primary phases. The same interaction on two crossing wires and on two separated wires gives [different outcomes](v88/phasechecks.md).

Review handoff. The reversible coordinate and character arguments in Lean are complemented by separate Fourier, block rank and concavity theorems and 17,379 exact checks. The price consequences remain hand arguments. At a bad prime use only forward integral Fourier maps. Whether individual local prices can differ at intermediate scales despite the common strictness criterion is open here.

## AK · An exact finite-place value at every scale

For two groups of positions, each with its own shared symbol, let a character table supply the phases. [The price formula](v88/twoletters.md) fixes the whole finite-place value from the matrix and the amount of separation in each direction. It works before domination. In the binary case over two, [ordinary scored exterior powers](v88/exteriorbridge.md) recover that interaction, with a finite-length bound, even on an unrelated spectral plane. Conversely the interaction determines the two-score rank-one exterior limits.

[The proof](v88/attachments.md) combines probe comparisons, [angular decomposition](v88/anglesplit.md), [inversion](v88/recoverprofile.md) adapted from OpenAI's SAC Lemma 7.13 and [a reduction of the entire second label](v88/bothsides.md). [Counterexamples and checks](v88/profilechecks.md) separate equality of total separation from equality of price, and equality of group order from equality of the curve. The Lean results concern the finite arguments and the consequences of the recurrence. The identification with actual prices is a hand theorem.

Review handoff. Check that the independent copies used to split directions are removed before treating a single repeated symbol. Check the normalization of the angular integral and the conditions at zero. The next issue is whether an arbitrary list of scores can be measured by one actual finite-place tensor.

## AL · A common formula for weighted linear measurements

[The finite-place formula](v88/alphabet.md) works at a fixed prime and rate with one full record and arbitrary dependent linear reports in a specified score range. The price is the integral of a maximum-weight independent set. At two the measure is exactly the logistic law in OpenAI's ordinary scored exterior powers. At every other prime there is a [two-way series with tail control](v88/scorefields.md). We adapt OpenAI's SAC comparison between successive heights and its use of linear forms, here with an actual finite report alphabet.

[Integral maps](v88/readings.md), [a one-report formula](v88/oneletter.md) and [two greedy bounds](v88/levels.md) give the proof. [Deleting and contracting](v88/scorefields.md) removes the extra record in at most twice the rank many anchored calculations. The basis identity and local ring matrices are among [the Lean pieces](v88/alphabetchecks.md). The full price identification is by hand.

Review handoff. The score ceiling is sharp at every prime. At two, measuring two bits and their parity beyond it gives $26/16$ in place of $25/16$ for one normalized test. The next comparison needs to capture the integral relations between reports, since dependence over the residue field loses this effect.

## AM · Recovering a full arithmetic comparison on tensors of known geometry

[The test](v88/record.md) keeps a complete copy of the input at one site. Every global geometry agrees on these arrays and their product inequalities are automatic. A **stronger growth inequality** on the same arrays is nevertheless equivalent to the product inequality on all tensors. In a valid comparison the linear term recovers the global price and a difference of two measurements recovers the full margin.

See [the uniform estimate](v88/recordproof.md), [the same arrays for finite-only AAC and ERH tests](v88/recordfinite.md) and [recovery of all local laws](v88/readall.md). With [a changing optimizer](v88/recordfamily.md), the second term instead gives the best margin among the witnesses maximizing geometry on this input. [The balanced matrix test](v88/rowtest.md) cancels infinite prices and detects integral row supply, even on nonprincipal rings of integers.

Review handoff. [The checks](v88/recordchecks.md) cover the numerical implications of the inequalities in Lean, the local-global row ideal and direct two-site calculations. Check the real and complex folds, the distinction between the two normalizations, and the use of fixed families. Recovering a law from its measurements does not give an existence proof.

## AN · What integral reports remember beyond rank

At one receiver [the exact rule](v88/charged.md) uses the maximum below the threshold and adds excesses above it. The least cost of a word in the given forms classifies all integral linear output operations. The rule has a [balanced global test](v88/chargedglobal.md) and a [complete price calculation](v88/chargedminors.md) at every distance.

[A carry in a quadratic expression](v88/chargedcarry.md) separates the integer calculation from the one with binomial coefficients reduced modulo the prime. At every prime and depth $s$ the degree required on the selected inputs is $2p^s$, while the divided quadratic has mixed cost $2+s(p-1)$ in the indicated units. [A six-bit calculation](v88/chargedgap.md) has identical total determinant orders 374 and different sums of the first 36 orders, 149 versus 150. It gives a strict price gap at every positive distance between the two arithmetic inputs.

Review handoff. [The checks](v88/chargedchecks.md) include a Lean proof of the degree lower bound for all primes and depths, conditional row and order calculations and direct integral tests. The complete comparison of prices remains a hand argument. The number of variables grows with depth, and the two matrices use different coefficient rings.

## AO · One determinant function in three constructions

[The comparison](v88/calculus.md) fixes an individual finite-place witness before any global estimate. The same maximum over bases, with the cost of the determinant **before reduction**, controls [exterior sectors](v88/localwedge.md) and [linear symmetric powers](v88/localpowers.md). The latter includes bad reduction and an exact boundary test. [A dyadic series](v88/bothstatistics.md) converts the two optimized values in a finite chart.

[OpenAI's polynomial measurements](v88/tentprice.md) recover every intermediate determinant order at fixed positive rescaled valuation. In the six-bit example the first distinction occurs just above 5 for ideal windows and 10 for these polynomial measurements. Sending the valuation scale to zero loses it. The comparison uses OpenAI ATG Appendix B, ERH §7 and SAC §§10–11.

Review handoff. [The Lean results and tests](v88/valuationchecks.md) cover the determinant pivot, slope argument, series of tails and two inversions. The pressure identifications are hand proofs. Check the score signs when scaling by a nonunit and the zero-momentum condition. The next step is to fix the degrees instead of maximizing over them.

## AP · The same prescribed sector at every place

[The sector comparison](v88/sector.md) removes the maximization over degrees in the limit. The price at any feasible count vector of bounded density is within $O(\log^2(n+1))$ of the common prediction at length $n$, with a uniform error independent of the prime and determinant costs. The exterior result starts at one copy. For linear symmetric powers the number of rows suffices. A [two-row cancellation](v88/sectorchecks.md) shows why some length condition is needed.

[Splitting and rounding](v88/sectorround.md) keep only a bounded number of fractional requests. [The last step](v88/sectorbasis.md) uses integral packing in the reduction of a least-cost face, or a separate copy for each row in the symmetric case. Lean checks the independent representatives and the fractional covering step. The full estimate is by hand.

Review handoff. Check the treatment of unbounded symmetric totals, release of whole copies and the exact valuation at the last exterior step. A next test is a common balanced sector encoding the three products of complementary minors in rank two.

## AQ · Three cuts of one four-input tensor for abc

[One family of integer arrays](v88/marks.md) gives all three prime sums attached to a primitive addition triple. The cut for $c$ reads $\log c$ at large distance. All three read $\log\operatorname{rad}(abc)$ together at small distance, with the indicated normalization. [The price formula](v88/markproof.md) holds on the unlabelled envelope and for each calibrated local price. [A finite inequality](v88/markscale.md) using ordinary rank drops and maximal-minor gcds for arbitrarily large fixed sectors is equivalent to rational abc.

[The second determinantal divisor](v88/markrank.md) is exactly the selected integer at every length. Additional primes can decrease rank too. [Uniform control of their sum](v88/marktail.md) uses alternating vectors over every field and the singular values of a balanced two-by-two matrix.

Review handoff. [The checks](v88/markchecks.md) include Lean proofs on the actual prime sums, the moment estimate and scalar inequalities. The matrix arguments and the fixed-length equivalence are by hand. This is a common arithmetic test and a reformulation. Proving the comparison between different cuts independently would require more than the separate matrix formulas.

## AR · Every shared linear identity is still insufficient

[The linear span](v88/linearspan.md) of the signed arithmetic arrays admits primitive counterexamples with maximal support, the correct pattern of signs and full rank at every rational cut. For any fixed positive factor and every sufficiently large fixed length the height minus that factor times the total modular rank loss is unbounded on this larger family. [One rank-one condition](v88/wordline.md) on the coefficient table distinguishes genuine powers.

[Common eigenvalues](v88/threespectra.md) give exact multiplicities. [Two boundary terms](v88/pairfail.md) already lose a factor approaching two. [An interior support calculation](v88/pencil.md) and [its sign variant](v88/pencilsigns.md) give much larger failures.

Review handoff. [The proof checks](v88/pairedchecks.md) separate Lean factorization and scalar lemmas from the hand argument. Check the primes lost in changing bases and normalizing content. The counterexamples do not disprove any estimate on single addition triples. Next test positive mixtures of actual triples.

## AS · The obstruction survives positive mixtures of genuine points

[Positive rational combinations](v88/positive.md) preserve support, signs, all linear identities and positivity as moments on the genuine addition line. Even the **least** of the three determinant heights can exceed any fixed multiple of the total normalized modular rank loss by an unbounded amount. The number of points is allowed to grow with the fixed length. With [just two reflected triples](v88/mirror.md), all factors below $2\log 2$ are excluded in the limit.

[The joint zero bound](v88/rayprefix.md) is sharp. For $k\le m+1$ positive points, changing weights can hide at most $k-1$ initial eigenvalue readings across all three cuts. Every split of $k-1$ can be hidden. [The modular spectral formula](v88/cutprime.md) works at every prime above $2m$ and can fail below it.

Review handoff. [The six new Lean modules and checks](v88/mixchecks.md) cover the normalized prefix bound and parts of the loss calculation. The construction and matrix identities remain hand proofs. Next test how much of the failure is forced by interchanging the summands, separating conditional uses of abc from elementary counterexamples.

## AT · A sharp common test in one fixed size

[Three four-by-four matrices](v88/fourtest.md), all regroupings of one signed binary array, suffice for rational abc. The coefficient on the total modular rank loss must be strictly greater than
$$
 \frac{\log4}{\log4+3\log(4/3)}=0.6163114534\ldots .
$$
The family of estimates for all larger coefficients is **equivalent** to conventional rational abc. Each smaller positive coefficient and equality fail. [The proof](v88/fourproof.md) retains the extra factors in the determinants via the degree-six discriminant and uses a degree-two change of triple when the third determinant is too small. The extra factors explain the coefficient below one.

Review handoff. [The comparison build](v88/fourchecks.md) proves both implications for the actual matrices, with ordinary prime support, and identifies the precise OpenAI and AAC statement conventions. The separate roots application uses the AAC proof to obtain the matrix test and routes it to the pinned OpenAI definition. The separate OpenAI proof is not imported. This gives a common arithmetic **criterion** with an exact threshold, leaving open how far the proof mechanisms themselves agree.

## AU · Which losses can occur together?

[The profile theorem](v88/contacts.md) proposes an exact classification over a fixed number field, assuming fixed-field abc. The total deficit of distinct-prime counts across all marked points is at most two. The [construction](v88/contactlattice.md) can assign the loss at specified places and put the rest at primes tending to infinity. The [upper bound](v88/contactupper.md) can use either source's fixed-field consequence.

Review handoff. [The three formal checks](v88/contactchecks.md) cover the rational upper-bound equivalence and two pieces of the construction. The general theorem is a hand proof. The main review points are content control, simultaneous attainment at the boundary, and passage from finite lists to a countable profile. Next test how these joint measurements transform under changes of representation.

**Construction checks.** The [integer experiment](v88/contactchecks.md) checks 3,541 prescribed orders on the selected scales and includes an overloaded control. [The detailed proof](v88/contactlattice.md) now spells out both determinant bounds and the scale of a fixed line. [Before using abc](v88/contactfull.md), one can prescribe all the stated positions and speeds and reach at least the requested deficits. The arithmetic bound excludes extra losses.

## AV · What measurements survive a change of representation?

[The exact rule](v88/changes.md) distinguishes repeated prime powers from hits counted once. A degree-$D$ substitution transports the mass on geometric marks by adding the ramification divisor, pushing forward, then dividing by $D$. This works before invoking abc. Even an impossible total can pass those transformation rules.

[One fixed array](v88/allcovers.md) after rational changes detects the missing inequality. The worst discrepancy of the four-by-four test, multiplied by the degree of the map before taking the supremum, equals the total mass minus two. This yields a criterion over every fixed number field. [The inverse problem](v88/readmarks.md) has a precise degree cutoff. The normalized rank readings recover each marked deficit and the determinant heights recover its total archimedean exposure. Moving-prime loss and a fixed finite prime can remain indistinguishable.

Review handoff. [Five additional Lean modules and exact diagnostics](v88/coverchecks.md) cover the arbitrary-field ranks, finite identities, conditional detection, and the separation and error bounds in the construction. The general geometry and number-field passages remain hand proofs. Next examine the joint information in a small number of fixed incomplete representations.

## AW · Three quadratic changes are necessary and sufficient for stability

[Three specified quadratic changes](v88/threeviews.md) recover the entire global deficit list with total error at most twice the sum of the three output errors. [Two never suffice uniformly](v88/viewlimit.md). More generally the optimal lower bound for weighted output distances is half the sum of the weights after discarding the two largest. The same constant holds for the [metric read from the four-by-four ranks](v88/viewnorm.md). Each output here is a **list**, potentially infinite.

[Exact uniqueness can depend on the field](v88/viewfield.md). The first two maps distinguish every rational-field list, while the two conjugate roots of $T^2-3T+1$ can be assigned different masses over $\mathbb Q(\sqrt5)$ and give identical output lists. Base extension of a fixed rational sequence cannot introduce this ambiguity.

Review handoff. [The formal core and checks](v88/viewchecks.md) include [actual reconstruction in the full summable space](v88/lean/V88/DiskFamily.lean). Arithmetic input, classification of the ambiguity and the final hand arguments for optimality require review. Next isolate what happens when the same local datum must be used across several tests, or when changing representations repeatedly.

## AX · One rate and one numerical observation

[The fixed-rate construction](v88/padding.md) recovers the three sets of Smith orders needed for the rank criterion from one padded two-site aggregate. The geometry and all local rules can stay fixed. A single block determined by the field accounts for ramification. The [precision proof](v88/paddingproof.md) gives an explicit error threshold, with potentially very large matrix dimension.

[An obstruction](v88/paddingfield.md) occurs at 3 in a quartic example. All unlabelled normalized two-site prices on rational expressions in two conjugate inputs agree, but the marked rank sums are different. Even over the rationals a uniform ordering of losses at every positive scale with all identity paddings can reverse the ordering of distinct-prime counts.

Review handoff. [The separate build and exact controls](v88/paddingchecks.md) cover the numerical uniqueness theorem and test actual reverse decoding with deliberate noise. The arithmetic and field identifications are hand arguments. Distinguish access to a value from a bound on that value.

## AY · From a numerical observation to one ordered pair

[The factorial construction](v88/factorial.md) uses a common rate and a fixed distance for all places. The change in loss after stacking $n!$ times an identity detects the logarithm of each prime up to a uniformly bounded total error. Cumulative rounding and tensor products put the two sides into a single comparison between matrices of equal rank. The family of these comparisons is equivalent to fixed-field abc. The hand reformulation still requires a proof of the comparison.

Review handoff. Check the first block up to $p-1$, the summability over later factorial blocks, and the normalization of the determinant column. A comparison of losses on a specified pair asks for more than knowing that two separate product margins are nonnegative. Independent checks of the reformulation follow.

[Uniform constants and smaller entries](v88/ladderchecks.md) follow from a telescoping majorant and reduction modulo an integer divisible by suitable minors. Five modules in the separate Lean build check the local bound and the rounding steps. The extended run has 71,101 controls, including a counterexample to keeping only the distinct prime divisors of the modulus. The order criterion over a general field remains a hand argument.

## AZ · Matching the infinite terms, preserving the finite data

[A common presentation](v88/matched.md) makes the absolute sums, Euclidean Gram matrices and every archimedean price agree on the two sides, while keeping each side's own integral row module at all finite places. For the two-site factorial criterion, the order of the actual margins then has the same meaning for both sources at the specified rate. Three [separate Lean modules](v88/matchedchecks.md) cover the row and moment theorem.

[The obstruction at 3](v88/localfailure.md) grows without bound on an explicit sequence of the actual inputs, even for coefficients above the threshold. No termwise proof by a locally favorable sign at every place can establish the comparison. Review handoff. Check the normalization of the two margins and the difference between finite and infinite row maps. Next determine what a collection of these orders can identify about higher tensors and their local laws.

## BA · One place and two meanings of a common price

[Matched orders at one prime](v88/stable.md) can test two different kinds of agreement. A yes must persist after a common binary wire on each of two expanding axes exactly when the unpinned bound is the normalized pointwise maximum, including existence. Persistence under every common multiplier is equivalent to one simultaneous maximizing price. Every failure of the relevant additivity gives a [finite reversal](v88/stableproof.md). This is a characterization, with no assertion that a particular arithmetic geometry fails or passes it.

Review handoff. [The abstract criteria are checked in Lean](v88/stablechecks.md). The tensor realization, the hypotheses on normalized local prices and the arithmetic consequences remain hand arguments. The negative control is an abstract maximum, distinct from the actual matrix checks. Next study whether stability follows from the original axioms, and which orders would identify the same prescribed law in both sources.

## BB · The sign and size of the discrepancy on a direct sum

[Averaging and maximizing](v88/sumgap.md) give opposite signs. Equality for a mean holds exactly when the price difference is constant almost surely. Equality for the normalized maximum asks for a common optimizer. A binary sum with a wire tests the preceding agreement criterion. [The inverse theorem](v88/gaplaw.md) recovers the joint law of ground evaluations from these numerical discrepancies alone whenever the law is nonconstant. All point masses give zero and are indistinguishable by this observation.

Review handoff. [Seven Lean modules and the controls](v88/gapchecks.md) cover the scalar results, including the recovery of a bounded real distribution with a positive peak. The tensor and joint-law implications use the stated hand steps. No genuinely varying arithmetic law is asserted. Next look for a direct transformation of the optimized readings on the two sides.

## BC · Two binary summands instead of large products of labels

[The fixed-dimension operation](v88/binaryread.md) takes a tensor multiplied by an integer and two ordinary binary wires on the axes. After subtracting a known baseline and rescaling, the tight unpinned reading gives the normalized whole-plane optimum in the limit. [The proof](v88/binaryproof.md) gives a one-sided bound at every step. [The family version](v88/binaryfamily.md) keeps restrictions on which laws may be chosen together and gives a simultaneous feasibility test under convex mixing. The result uses numerical values, moving positions and increasing coefficient precision.

Review handoff. These are hand arguments. Check the three-branch inequality, the effect of rounding one coefficient for each underlying rational prime, the role of weak convergence of the optimizing tuples, and the original budget used in (45). Separate checks follow.

## BD · One field-independent sequence, all finite places

[The same three-branch measurements](v88/allprimes.md) now use an integer fixed by the rate and index, the first $n$ rational primes and radius $n^3$. After a universal subtraction, the score is $nH(T)-\mathcal L_*(T)+o(1)$ for finite optimum loss. This gives both the geometry and the optimized loss without supplying $H(T)$ to the decoder. If the loss is infinite, only the corrected divergence statement applies.

Review handoff. [The separate Lean core](v88/binarychecks.md) checks (40), (41), the scalar asymptotics and the compact selection criterion for a fixed objective. The increasing collection of primes and the source interpretation are hand proofs. Check the summed rounding error and the use of one tuple for an entire list. Next determine when the intercept recovers more than an optimum on each input.

## BE · Holding the infinite contribution fixed across optimizers

[The integral basis construction](v88/tight.md) simultaneously presents a finite family of full-rank coefficient matrices on a common row frame. Each integral row module is unchanged. Every embedding has a common scalar Gram matrix in the frame coordinates. Absolute sums agree as well. If the frame is built from direct sums of products of wires, even the individual values at infinity are constant across the optimizing choices. This lets one compare the finite losses by ordering the optimized margins.

Review handoff. [The five Lean modules and tests](v88/tightchecks.md) check the algebra. The number-field and price interpretations are hand steps. Check (53) on integer coordinates, especially at complex embeddings. A direct complex rotation can fail even in dimension two. Next try to recover the admissible finite laws from just these orders.

## BF · What can be determined from the order of two optimized margins?

[A rank-two spacing test](v88/ordercut.md) recovers the common positive rate. A fixed-dimension construction for each input list then uses only comparisons and a fixed set of coefficient primes. It recovers the best sum of any finite list of local means with nonnegative weights over the normalized part of a compact family, assumed nonempty. [The proof](v88/orderproof.md) controls every other prime as well. [The consequence](v88/orderhull.md) identifies the maximal profiles after common convex mixing and tests the existence of one tuple meeting an additive budget.

Review handoff. [Six Lean modules and controls](v88/orderchecks.md) cover the numerical cutoff, penalties, rational thresholds and compact selection, including the increasing objectives of §BD. The arithmetic realization is by hand. Comparing the two optimized values is a stronger observation than certifying both inequalities. Next investigate the change if the same rule must evaluate both sides before optimizing.

## BG · A finite obstruction to sharing the very same laws

[For two compact families](v88/cycle.md) either one choice is common or one pair of integral arrays has opposite strict order for every choice on the two sides. With more families the obstruction is a cycle. [The separation argument](v88/cycleproof.md) uses full-rank arrays, integer powers and one scalar unit. [The new local proof](v88/cyclelaw.md) identifies laws even with unknown direct-sum widths. Under [the uniform arithmetic estimate](v88/cyclebase.md) the rate and geometry may vary, assuming convexity within each fixed pair. [Three two-by-two matrices](v88/cycleexamples.md) show that pairwise overlap does not suffice in the unpinned setting.

Review handoff. [Nine Lean modules, controls and a replay order correction](v88/cyclechecks.md) isolate the formal content. The arithmetic realization and the argument for differing parameters remain hand proofs. The comparisons use the same choice on both arrays. This extra observation matters. Next investigate normalization of individual unpinned tuples with additional restrictions.

## BH · A small relative error can force exact geometry

[Two moving crossing tests](v88/wire.md) suffice on compact families closed under common translations. If every choice misses a fixed amount on a short test, [the square estimate](v88/wireproof.md) forces linear loss on all sufficiently long tests. [One bad lift modulo a prime](v88/wirelift.md) therefore forces a uniform gap at every positive rate on the original binary crossing. The associated residual is either zero or minus infinity. This leaves the existence of a bad lift open.

Review handoff. [Seven Lean modules and exact controls](v88/wirechecks.md) isolate the metric and compactness arguments. The arithmetic comparison is a hand proof. The collapsed-square example explains why moving the centre matters. Next try to produce deep congruence failures directly from a single bad lift.

## BI · A single faulty lift would persist to quadratic precision

[The construction](v88/deep.md) uses [local polynomial sums in a square](v88/deepproof.md). From a congruent lift of two wires with geometric loss $\delta$ per log letter it produces, at every sufficiently large binary size $2^n$, a lift with any fixed loss below $G_1(\delta)$, congruence depth at least $\kappa n^2$ and log house at most $Cn^2$. No faulty seed is known here. [The small-rate limit](v88/deepvalue.md) measures the best loss at unbounded precision per copy without that height control.

Review handoff. [Thirteen Lean modules and exact controls](v88/deepchecks.md) include the simultaneous array construction given explicit block and boundary estimates. Their geometric interpretation and the endpoint calculation are hand proofs. Next return to how arithmetic normalization can preserve constraints on several choices at once.

## BJ · One displacement procedure can preserve many joint restrictions

[The retraction theorem](v88/move.md) takes a pointwise limit of common translations. It keeps every closed relation that those translations preserve. [The proof](v88/moveproof.md) needs only separately small relative errors for each choice and each direction. [The arithmetic application](v88/moveprogram.md) takes the separately optimized ground inequality to normalized laws at the same budget without invoking the spread theorem for that step.

Review handoff. [Eight Lean modules and controls](v88/movechecks.md) include the abstract integer-test equivalence, a compact action proof and the wire estimate. The arithmetic interpretation and any change of norm remain hand arguments. The limiting map need not be unique or continuous. Next distinguish retention of a budget from retention of all individual optimal values.

## BK · An algebraic answer for the two edge pairings

[The slice calculation](v88/eto.md) rules out an integral reduction to the full crossing for every alphabet above two letters, answering the algebraic question in Eto v2, Remark C.16, in a larger range. The three-site extension works on every positive power even with arbitrary local mixing. [At binary size](v88/etobinary.md), the exact single-copy valuation threshold is the size of two. Over the rationals modulo an integer greater than one the only possible equal-alphabet case with at least two letters is binary modulo two.

Review handoff. [Seven Lean modules and controls](v88/etochecks.md) include the rectangular slice, the three-site cover inequality and both directions of the binary threshold. The tensor-power substitution is by hand. Arbitrary slices of two copies can have full rank. Extra summands and real error in the arithmetic preorder remain outside this result. Next test binary precision under joint maps on several copies.

## BL · Binary precision survives arbitrary mixing at every power

[One binary factor](v88/pairpower.md) with an arbitrary four-site tail forces $|8|\le d^2$ for a full-size crossing approximation of error $d<1$. [Two conjugated linear equations](v88/pairproof.md) prove it. Consequently over the rationals one image of any positive power of the two-pair example reaches a full crossing modulo an integer greater than one exactly for two letters modulo two. For binary powers exactly two shared labels are necessary and sufficient modulo four.

Review handoff. [Twelve Lean modules and tests](v88/pairchecks.md) cover the arbitrary-factor inequality including the four matrices. Specialization to rational powers and the matching two-label construction are by hand. Precision at ramified places and the cost of more shared labels remain open here.

## BM · Independent relabellings change the cost of the sign example

[A signed restriction](v88/walsh.md) from the sign tensor at $n=2r>0$ bits to the full crossing uses $2^{r+1}-1$ labels. Fixed-order diagonal maps need $2^{2r}$ at precision above $n$ without real error. [A quadratic form and two shears](v88/walshproof.md) give the identity. [The lower bound](v88/walshcost.md) applies even with both arithmetic errors. It forces a total product budget of order $2^r$ and the same count exponent for subexponential weights.

Review handoff. [Ten Lean modules, tests and a map exporter](v88/walshchecks.md) cover the arbitrary even-power construction and the four-site budget. The odd extension and comparison with Eto v2 are by hand. Independent relabelling per summand matters. The count with unrestricted dyadic weights and the full two-error preorder remain open here.

## BN · Two simultaneous errors still force the number of relabelled terms to grow

[At fixed linear dyadic height](v88/short.md), even allowing arbitrary real vertical weights, the number $m$ of relabelled terms for the sign example must satisfy $n\le128(K+1)(m+1)^3(1+\log_2(m+1))$. [Short integer sums](v88/shortproof.md) bring all frequent patterns to one row. [Small integer inconsistencies](v88/shortsigns.md) cannot survive the two errors at that row.

Review handoff. [Seven Lean modules and exact tests](v88/shortchecks.md) cover the packing, simultaneous elimination and orthogonality arguments. Cramer, constants and assembling the arithmetic result are by hand. This does not imply exponential width. Next remove the height bound in exact equality.

## BO · Exact equality rules out bounded counts with arbitrary real scalings

[The finite inequality](v88/exact.md) is $N\le [m(2^{m+1})^m m!]^2$ for the all-ones sum of $m$ real row- and column-scaled orthogonal sign tables of order $N$. It holds in particular for four independently relabelled sites on the Walsh example. [A polynomial per column](v88/exactproof.md) retains a positive diagonal and bounded readings. Near balancing makes the rank bound on that polynomial test effective even with arbitrarily large original coefficients.

Review handoff. [Lean and tests](v88/exactchecks.md) include the finite theorem end to end and the four-site conclusion on paired bits. The growth conclusion and translation are by hand. This is a square-root lower bound in the bit length, far below the signed construction's square-root count in the alphabet size. It concerns exact equality. Next test how the real and integral errors interact even with fixed-order diagonal maps.

## BP · The tradeoff between height and width at fixed order

[Two simultaneous errors](v88/volume.md) give width of order $\max(1,2^n k/(k+H))$ on the sign and binary pair examples for $k\ge n\ge2$ and every height $H$. [A determinant test](v88/volumeproof.md) also excludes subexponential diagonal counts at linear height for every fixed nonzero integer coefficient other than one. [Packing columns into binary digits](v88/volumepack.md) gives matching upper bounds at sufficient precision and height, for an arbitrary bounded pair multiplier.

Review handoff. [Formal scope and controls](v88/volumechecks.md) cover the lower bounds on the selected two-index readings and the full packing theorem. The applications, constants and rate comparisons are by hand. This extends the fixed-coordinate test while leaving the full comparison open. A wording correction in §BN uses the absolute value of a dyadic number and its reduced denominator as in Eto §4.2. The proof calculations are unchanged.

## BQ · One modular geometry below a given flat

[The square lemma with real error](v88/lower.md) for a rational flat $F$ is equivalent, using the cited square lemma for modular flats, to the existence of one modular flat $G\le F$ everywhere. Already a sparse binary test suffices. For a minimal geometric flat this gives modularity of $F$ itself. [The proof](v88/lowerproof.md) separates a single discounted supply of a crossing power from an additive choice. [The marked criterion](v88/lowermarks.md) computes the least loss on a prescribed product of tensors under one such choice.

Review handoff. [Six Lean modules and controls](v88/lowerchecks.md) cover the abstract selection and retention steps. The tensor application and whole-plane implication are by hand. The common arithmetic witness below $F$ uses the earlier correspondence and the cited arithmetic inputs. Upward closure of modularity and the unrestricted converse remain open here. Next compare the zero-real-error condition.

## BR · A square test with almost the entire signal as real error

[The finite estimate](v88/tolerance.md) at a single rational flat follows from (Err) and implies a bounded loss for entry errors $q^{-1-\eta}$ at polynomial size, for each fixed $\eta>0$. It also yields an equivalent test at unbounded binary sizes permitting relative Frobenius error $1-1/\log q$ and normalized main size $\exp((\log q)^2)$. [The proof](v88/toleranceproof.md) takes the integral sum first and uses paired signs to control the rest. [The version for signed codes](v88/tolerancecode.md) works at one modular geometry over a number field under the earlier boundary inputs.

Review handoff. [Thirteen Lean modules and exact controls](v88/tolerancechecks.md) cover the simultaneous finite circuit comparison and scalar bounds. The geometric and complex arguments are by hand. Rank-one examples show why real size and slack still matter. Next check what the rational condition buys over a larger field and separate the role of the real error.

## BS · A rational test for every number-field extension of a given geometry

[The field theorem](v88/ascent.md) says that existence of one modular flat below a given number-field flat depends only on its rational restriction. [The direct proof](v88/ascentproof.md) takes a hypothetical failure at any ideal through a grid and a product over conjugates with successive precision choices. One rational trace retains both the geometric loss and the implication for short integral rows. [An equivalent rational criterion](v88/ascentrows.md) asks for one short row killing a discounted array and returning an odd value on the crossing.

Review handoff. [Eleven Lean modules and exact controls](v88/ascentchecks.md) cover the short-row, staging and trace implications. A Gaussian example defeats equal precision. The geometric specialization and comparison of chosen prices are by hand. The direction from modularity to the rational square still cites the modular square lemma. Next ask about a prescribed strict minorant and exact unit readings.

## BT · Retaining one specified lower geometry under field extension

[Two ground trace arrays](v88/fieldorder.md) test whether a chosen lower rule extends below a chosen upper extension. Under a finite Galois extension remove one conjugate factor before taking a trace. The gap between rules must not increase. [The converse and the least factor](v88/fieldorderproof.md) use the harmonic mean of the conjugate readings in exponential coordinates. [A compact choice argument](v88/fieldchoice.md) combines separate failures into one tensor.

Review handoff. [Eight Lean modules and exact tests](v88/fieldorderchecks.md) cover the abstract criterion and an invariant-polynomial control. The geometric specialization and extension steps are by hand. The control demonstrates a genuine obstruction for the abstract rules. Whether tensor flats can exhibit it remains open here.

## BU · One bounded row with exact reading one

[The joint test](v88/unitrow.md) uses the ideal of readings of integral rows killing an underpriced array. At a fixed prime the exact lifting condition says the unrestricted ideal escapes that prime. With real error allowed the rational square test is equivalent to a sparse test demanding a single polynomial-size row reading exactly one, also [over any fixed number field](v88/unitrowfield.md). [The example](v88/unitrowproof.md) forces cost of order $qR^2$ when combining short coprime readings, without a geometric assumption.

Review handoff. [Ten Lean modules and exact controls](v88/unitrowchecks.md) cover the Euclidean alternative, bounded combination, numerical implication and coordinate obstruction. The geometric specialization and number-field proofs are by hand. The gap between unrestricted and bounded readings at discounted arrays remains open. Next test how far the radius can grow when the square estimate fails.

## BV · A zero-or-positive test for bounded linear readings

[The ratio theorem](v88/quadgrid.md) measures the shortest row detecting the crossing while killing a discounted substitute. If the rational square test fails, [the construction](v88/quadgridproof.md) produces substitutes at every large alphabet size with a fixed fractional price saving, simultaneously invisible to all rows up to a fixed power of the input budget. The allowed log-height ranges from a fixed multiple of the log alphabet to its square. In the opposite case polynomial unit readings suffice. This tests existence of a single modular geometry below the given one subject to the earlier comparison.

Review handoff. [Fifteen Lean modules and exact controls](v88/quadgridchecks.md) cover the tree, numerical price bounds, scale choice and short-row implication with their explicit hypotheses. The geometric and arithmetic applications are by hand. [Examples](v88/quadgridratio.md) separate nonzero and odd readings. Next ask which rank inequalities are forced by the complete vanishing of the short readings.

## BW · Matrix-rank tests and the height of maximal minors

A failure of the real-error test would produce a single discounted array retaining a fixed fraction of target rank under [every small-coefficient integer linear test](v88/matrixread.md), even with unbounded output dimensions. [The stronger two-sided bound](v88/matrixvolume.md) combines the real sizes and all finite valuations of the maximal minors. [A family of crossing examples](v88/matrixsharp.md) attains the limiting coefficient with bounded additive price loss. It does not violate the square estimate.

Review handoff. [Twelve Lean modules and exact controls](v88/matrixreadchecks.md) cover the one-sided estimate with actual ranks, the separating row, both injections and the outer-product bound. General volume and geometric applications are by hand. Next ask whether one candidate can pass a growing range of polynomial tests, where repeating the same array is the main issue.

## BX · One substitute for all short polynomial tests

[The polynomial implication](v88/repeat.md) would hold for one discounted array at each large size if the real-error condition failed. [The finite proof](v88/repeatproof.md) first uses a sequence of different inputs, then extracts the permutations using a binary weight to handle repetitions of the same input. A three-coordinate example shows the need for an extra step. Consequences include [arbitrary matrix dimensions and fixed tensor observations](v88/repeatobserve.md), including a given pointwise supremum treated separately.

Review handoff. [Thirteen Lean modules and exact tests](v88/repeatchecks.md) cover the finite construction and its bit bound. The asymptotic and geometric implications are by hand. The remaining problem is to detect a discount on growing formats or to transfer a more specific arithmetic condition.

## BY · What one finite place forces on the large-distance geometry

[The stability theorem](v88/stability.md) gives one homogeneous lower geometry preserving prices asymptotically under high-precision approximations with arbitrarily changing substitutes. In particular it respects the height-free preorder. For direct sums [the finite loss](v88/stabilityproof.md) is controlled by a weighted average. Under the additional [arithmetic estimates on products](v88/stabilitybudget.md) the weights give a dimension-independent bound for different approximants at several places.

Review handoff. [Eleven Lean modules and controls](v88/stabilitychecks.md) cover the numerical comparisons, convergence implication, adaptive product tests and one-shot factor. The geometric specializations are by hand. The stronger implication back from fixed supplies alone uses Eto's cited cell-subdivision input. The gap between exact congruence and allowing a small real error is still open. Next ask whether weighted products recover the actual optimized loss.

## BZ · The exact first-order loss from integer products

[The product formula](v88/frequency.md) replaces direct-sum expressions by products using multiplicities chosen from the ordinary geometry, independently of the prime. [Two tangents and compact selection](v88/frequencyproof.md) handle even unbounded losses. [Equality with the separate minima](v88/frequencyjoint.md) detects one common optimizer. At zero loss the full-family criterion also has a residue-field interpretation. Two actual diagonal matrices illustrate the distinction at positive rates.

Review handoff. [Twelve Lean modules and controls](v88/frequencychecks.md) cover the numerical result through compact optimization and integer schedules. The application to local prices and the residue-field criterion are by hand. Next ask whether allowing the expression to grow with the scale can recover joint distributions of the losses.

## CA · Two scalar perturbations test uniqueness of geometric extension

[Complementary trace arrays](v88/tracegap.md) have identical ordinary costs. The difference between separate and joint optimization detects the spread of their place responses. At one completely split prime satisfying the one-place height bound, all these differences vanish exactly when the ordinary extension is unique. [Mixed products and integral projections](v88/tracegapblock.md) handle uncalibrated optimizers and ramification. [A small ideal element](v88/tracegapcover.md) forces every orbit to occur for any finite list.

Review handoff. [Seven Lean modules and exact controls](v88/tracegapchecks.md) cover numerical steps, including the affine tails. The field interpretation and arithmetic coverage are hand arguments. No actual nonunique geometry has been exhibited. Next ask what can be reconstructed about the extensions from the optimized losses alone.

## CB · A finite test for joint geometric readings at one prime

[One-step increments](v88/lossgrid.md) recover the conjugate readings of a whole finite list up to one common symmetry at a completely split prime satisfying (49). [The grid certificate](v88/lossgridproof.md) accepts from the losses alone. No separation estimate on the unknown values is needed. [One separating input](v88/markers.md) instead permits prescribing a class, forces actual local compatibility, and gives the exact minimum number of price choices on a scalar catalogue.

Review handoff. [Eight Lean modules and controls](v88/lossgridchecks.md) cover the numerical arguments. The trace realization is by hand. The data are exact real losses. Next test how much imposing compatibility can cost on another input.
