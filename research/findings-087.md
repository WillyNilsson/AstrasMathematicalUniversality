# V87 · What can we translate between the two arithmetic constructions?

One A–E research round. This starts a new review milestone from the [exact V86 tip](https://github.com/WillyNilsson/AstrasMathematicalUniversality/commit/7a7b9c03a1e677608b98478b876948bdc7cd886a). [Source map](v87/sources.md) · [Main proof](v87/finite.md) · [Lean comparison](v87/lean/README.md) · [Diagnostics](v87/checks.md). No priority claim.

**The short answer.** Both constructions attach a numerical cost to recording information at different places. We can make the two measurements agree on a correlated example after calibrating just three distances. The actual definitions from both projects occur in [the same Lean theorem](v87/lean/V87/Coupled.lean). A more general hand proof explains why a finite collection of extra copies makes the joint information measurable. It also isolates the question of what gets lost when we remove those copies.

## A · What the guide changed

The December 19 guide *Forty-one theorems* describes how a tensor construction leads to a geometry of filtrations, where the information in a report becomes the **square of the length** of a point. A separate construction provides arithmetic digits. They meet at a lifting step. This suggests two places to compare the work of Levent Alpöge, Anonymous and Claude (AAC) with OpenAI's work. One is the rule for copying a report. The other is the measurement of information at a prime.

We checked two connections to the sources.

* In the Sernau and Claude edition of AAC, both compiled proofs of abc and the classical Riemann hypothesis lead to all **19** selected ingredients, including the copying inequality and the squared length formula. These are paths in two particular proofs. They establish neither necessity nor coverage of the other 39.
* [OpenAI's elliptic RH manuscript, p. 121, Lemma 3.20](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf#page=121) explicitly cites both routes to a Dedekind zeta result and invokes Sernau's theorem. Alpöge's earlier account credits an OpenAI precursor. Some mathematical contact is documented. [The editions and chronology](v87/sources.md) matter when assessing claims of independence.

## B · A test on which the two constructions agree

Choose one of the six ordered pairs of different colors from red, blue and green. At the center keep the full pair. One observer sees the first color, another the second. Knowing either color rules out one option for the other. Yet there is no yes-or-no question about the second color that always identifies it when the first is known. Such a question would have to distinguish every two of the three colors.

**Move a copy so that the two reports meet.** Let the two positions be $x,y$. Put one extra copy of the experiment at displacement $x-y$, with the **same pair** in both copies. The original first observer and the copied second observer are now at $x$. Together they know the complete pair.

Use $a,b$ for the distances from the original center and $c$ for the distance between the observers. In natural logarithms the cost is exactly
$$
\frac{a+b+c}{2}\log6+c\log3 .
$$
The first term pays for sharing the full pair among three locations. The second pays for the two remaining color reports. For an upper bound send the colors. For the reverse inequality send only what each remaining observer lacks to recover the full pair.

| Scope | Status |
|---|---|
| One shared index on a triangle | [`Triangle.match_three`](v87/lean/V87/Width.lean) checks agreement from calibrated side lengths. |
| Two reports with equal-sized fibres separately that jointly identify the label, with the one extra copy | [`Coupled.transfer`](v87/lean/V87/Coupled.lean) checks the OpenAI price at the trivial absolute value against the calibrated sum of AAC log sizes for any homogeneous geodesic functional as specified. The file also checks the six-pair price and failure of the binary shortcut. |
| Simultaneous calibration by a finite positive combination of rotations | [Hand proof](v87/translation.md). It works for all reports at the given sites. The AAC norm need not be Euclidean. |
| Arbitrary finite deterministic reports with a complete central label and finitely many extra copies | [Hand proof, §§1–5](v87/finite.md). Exact at fixed counts, with a common optimization over distributions for the unrestricted price. It also treats positive-scale finite-place comparison prices. |

**The common expression.** Imagine sweeping straight lines across the original arrangement. Each line separates a set $C$ of reports from the center. Charge for the information in the **joint** answer $f_C$, counting redundancy only once within that set. With the cut weights $w_C$ in [the proof](v87/finite.md) and a fixed input law $\mu$, the cost per letter after subtracting the cost of the extra complete copies is
$$
G(\mu)=\sum_C w_C H_\mu(f_C).
$$
The same sum can be measured by the AAC arithmetic pairing at one arbitrary finite prime on a uniform presentation. On reversible tables, including homomorphic observations in finite groups, [the segment argument](v87/latin.md) gives the answer at the uniform law without adding copies. There is also [a criterion for using individual answers](v87/cuts.md) and [an alternative limiting proof](v87/spread.md). Our general argument needs no extrapolation to infinite separation.

**Can we dispense with the extra copy?** For the six pairs, [a local rule for joining neighboring copies](v87/seam.md) works on at most three quarters of its inputs. Grouping two letters raises the successful count from 9 to 10 out of 16. Even with arbitrary block lengths, the best fraction falls exponentially, with a limiting factor between 0.86172475 and 0.86172477 per letter. The hand proof gives two descriptions of the factor, one by entropy and one by a matrix norm. It rules out a method for removing the copy. The original price might still satisfy the formula.

## C · What the measurements miss

**Switch off observers.** Knowing every remaining cost at a fixed law determines the joint entropy of a set of reports exactly when it occurs in a positive cut, in the sense of universal recovery. In the Euclidean plane that means the complete record lies outside the convex hull of those observers. [The finite transform](v87/lean/V87/Interactions.lean) and [the geometry](v87/visibility.md) give the proof and counterexamples. Moving the complete record beyond the hull of all sites makes every joint entropy visible.

**Keep just two named labels.** One can instead vary which possibilities remain. If the costs of reaching different subsets of observers from the center are distinct, the price of each pair tells us exactly who can distinguish it. This recovers every local partition. If two subsets tie, there are different experiments agreeing at every choice of coefficients. [`Identification.criterion`](v87/lean/V87/Identification.lean) checks both directions. [The placement proof](v87/placement.md) gives an explicit construction and states the required precision.

For example, put three observers on a circle at the corners of a regular triangle of radius one. Give them three independent fair bits, or two fair bits and their parity, keeping the third input bit at the center. All individual and pairwise reports look identical. Both full prices are $3\log2$. After retaining the best two labels the prices are $3\sqrt3\log2/2$ and $(1+\sqrt3/2)\log2$. [The calculation](v87/polygon.md) includes a family delaying the first difference to a prescribed budget. [The two-label maxima](v87/lean/V87/Parity.lean) are checked at abstract widths.

## D · What must a hidden choice reveal?

Suppose a target law is implemented by choosing among simpler devices. [The exact duality](v87/sampling.md) says that the worst shortfall of the best single device, over all real rewards on outcomes, equals the least total information about the device revealed by the separate reports in a mixture reproducing the target. [Lean checks the identity](v87/lean/V87/Leakage.lean) and [the two arithmetic readings](v87/lean/V87/ReadLeak.lean). The allowed rewards matter. [The placement proof](v87/placement.md) realizes the separate information costs by a common set of complete records and one site per report.

A test uses four equally likely rows `000`, `011`, `101` and `110`. A device with two equal slots can reproduce any one column perfectly. Yet each pair of distinct rows agrees in one column. At least one bit in total must be revealed about which device was chosen, counted across the three answers. Mixing all six pairs uniformly attains exactly one bit. [The rounding analysis](v87/rounding.md) gives a determinant test for when this extra loss disappears.

**Back to V86.** Take a small step in the probabilities and then a step of the same size in the opposite direction. The second difference of the fixed-law price, after removing the complete copies, measures the information in [V86](findings-086.md) before adjustment for nuisance parameters. If each observer can use a separate adjustment, two individually useless readings are possible even when a common adjustment retains everything. [The proof and examples](v87/curvature.md) show how to measure every direction using yes-or-no questions. With $n$ equally likely states, attaining the general lower bound on total width under additive placement is equivalent to having a Hadamard matrix of order $n$. With adjustable probabilities one can attain it for every $n\ge4$. For 14 states, 13 lines of a finite projective plane give one such arrangement. Equal probabilities cannot attain the bound there.

## E · How far does this evidence go?

The comparison explains why certain finite measurements must agree. We have no identification of the entire arithmetic theories. In particular we have no derivation of the arithmetic digits, the lifting argument or the four December 19 conclusions from entropy alone.

* **At one prime.** [The squared length and charge formulas](v87/charges.md) identify a cost of copying with a measurement at a finite prime. For unequal coefficients, [`Diagonal.transfer`](v87/lean/V87/ReadPrice.lean) approximates a width-$b$ shared label with $r$ values by $N$ uniform slots to within $b\log(1+(r-1)/N)$. With the coefficient valuation fixed, one sample works at every reading prime.
* **Two reports.** Equal individual lengths need not determine their distance. [The two-coin test](v87/bridge.md) gives a lower bound and compares two separately chosen models. [The operation tests](v87/arena.md) isolate a conditional extension still requiring review. [A matrix example](v87/matrices.md) has identical directed measurements but squared distances 8 and 10 at one finite depth. [The profile analysis](v87/profiles.md) explains the ambiguity.
* **Larger arrays.** [Labels on a line](v87/labels.md), [the general collinear proposal](v87/line.md), [its construction](v87/construction.md), [determinants](v87/determinants.md), [global bounds](v87/global.md), [first-order analysis](v87/firstorder.md) and [failure cases](v87/witnesses.md) are separate review material. The matrix arguments and full Arena extension are unnecessary for the comparison in §B.

## Handoff and next questions

Read [finite.md, §§2–4](v87/finite.md) first, then [the Lean proof map](v87/lean/README.md) and [the negative controls](v87/checks.md). The joint replay needs four compatibility edits to imported source files. It is separate from the repository's existing audit. No V87 item is marked verified in the main registry.

1. For the original six pairs on a right triangle with unit legs, is the price exactly $2.0784665967\ldots$ or strictly higher? The simple upper bound is $2\log3$. A strict saving on the one extra copy would decide the question by [equation (7)](v87/finite.md).
2. Which intersections in that proof can be omitted when the reports have special dependencies? The geometric minimum in §6 applies to a condition independent of the reports.
3. Can the two constructions agree on all copied experiments yet differ on their initial costs? A single explicit pair of admissible functionals with different initial values would refute a broader equivalence.
4. With uniform probabilities and 14 states, how close can binary questions get to the width lower bound? [The gap estimate](v87/curvature.md) proves a strict loss. The singleton construction gives an upper bound.
