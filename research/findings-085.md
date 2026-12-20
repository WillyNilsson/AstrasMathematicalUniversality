# V85 · What changes when the observer gains a third label?

OBSERVE-085. One research round extending V75 and V82–84. Draft for independent review. No formal verification or priority claim. All statistical statements are local at the specified parameter point. Probes are evaluations of expected information, not single random samples.

## A · Classifying explanations for a binary information table

Use the real centered functions H on N uniform states, with inner product the mean product. The nuisance score space U is a subspace of H. Replace the target score by its full efficient residual r perpendicular to U, normalized to unit norm. Adding a nuisance score to the target does not affect the minimum over refits. For a finite report, let S be its centered functions. The reported efficient information is

    J(S) = min_{u in U} ‖P_S(r−u)‖² = ‖P_(S ∩ U-perp) r‖².

Indeed the orthogonal complement of P_S U within S is S ∩ U-perp. For a binary report with centered unit contrast y this gives J(y)=⟨r,y⟩² if y is perpendicular to U, and zero otherwise. For an equal split y is its sign vector.

Here is a finite description of all compatible (r,U) for any specified family of binary readings in [0,1]. It classifies the score geometry up to nuisance basis and target shifts, not the underlying probability laws.

1. Let V be the span of contrasts with positive readings. For each choice of signs solve ⟨r,y⟩=±√J(y) on the positives, and require ‖r‖=1. These equations fix the projection of r onto V whenever consistent.
2. For each candidate r let W=(V + span{r})-perp inside H. Keep precisely the subspaces U of W for which every observed zero y with ⟨r,y⟩ nonzero has P_U y nonzero. This is possible exactly when no such y lies in V + span{r}. Indeed W itself works under this condition.

Necessity and sufficiency follow by substituting the binary formula. If there are exclusions to enforce, a single direction in W suffices. Avoid the finite union of proper hyperplanes perpendicular to those y. Otherwise U=0 suffices. Thus **every realizable finite binary table in this scalar model admits a realization using at most one nuisance direction**, even if its original one had many. This says nothing about preserving joint observations combining two binary measurements. If any reading is one, equality in Cauchy–Schwarz fixes r up to sign and the sign search is unnecessary.

## B · A noisy stopping certificate

Assume only the normalized scalar model above, and known absolute error ε in each table value. Let p be the contrast with largest measured value b>ε. Put δ=√(1−b+ε). A negative radicand indicates inconsistent data. All contrasts measured strictly above ε lie in U-perp. The rank here is the rank of the known contrasts, not of a noisy score matrix.

Since |⟨p,r⟩|²≥b−ε, the operator norm of the difference of the two rank-one orthogonal projections is at most δ. Diagonalizing in their plane gives eigenvalues ±√(1−⟨p,r⟩²) when the directions differ. Thus |⟨p,y⟩²−⟨r,y⟩²|≤δ for every unit y.

If some measured value at y plus ε+δ is strictly below ⟨p,y⟩², y must be blocked by a nonzero nuisance projection. If the measured-positive contrasts span N−2 dimensions, U is therefore exactly their one-dimensional orthogonal complement inside H. Predict zero outside this span and ⟨p,y⟩² inside. This gives a uniform absolute error bound δ, even on unmeasured binary questions. Failure to certify is inconclusive.

The test uses 16 states, shuffled joint signs s,h with four of each combination, U=span{h}, and the nonsign target r=(20s+s h)/√401 (pointwise product). Measurements have seeded errors ±1/1000. Starting with 160 random splits we search improving swaps. All ten trials certified using 265–316 distinct probes. Across 61533 held-out split evaluations the maximum absolute error was 10/401, below the respective bounds √(1/401) or √(901/200500). This is a sufficient certificate. No uniform search cost, noisy membership bits or unknown normalization are covered.

## C · Identical swap visibility, different search costs

V84 measured the probability that a random balanced question changes value under a given state transposition. Here even the entire labelled array of those rates can agree while learning costs differ. This example uses a broader experiment with two independent channels sharing one target parameter. Both receive the same balanced split, applied to independent uniform draws. The first is a public calibration channel without nuisance. The second may have a nuisance parameter that only affects that channel. Independent centered scores imply addition of efficient information. The oracle returns the total.

For N=2m≥8, let v be the list 1,...,N−3,N²,2N² followed by the negative sum of those entries, all divided by 10N². Use v as the first target score. In units scaled by m² its contribution is (Σ_C v_i)² in [0,1/4). A swap across the split always changes it. Two positive entries differ, and a sum has fixed sign according to whether the last entry occurs. For swaps involving the last entry, orient both halves to exclude it. These halves share the positive entry being swapped. The other positive entries would have to split equally for their sums to agree. The largest remaining entry exceeds the sum of all the others, excluding equality.

Let the secret be an unordered balanced split with sign s. The second channel's contribution in the same units is either

* easy family, (Σ_C s_i)² with no nuisance, or
* hard family, m² at the secret split and zero elsewhere, from V83's isolated signal.

Both are integers, so the first channel prevents every cross-split tie. Each swap rate is m/(2m−1), the probability of separation. Rounding the scaled response removes the calibration channel exactly. The families even have the same full efficient information since the isolated nuisance is orthogonal to s.

For the easy family, find a reference split of nonzero sum. If the first sum vanishes, test single swaps on a connected two-star graph between the two halves. At least one edge changes the sum since s is nonconstant. Orient s so the reference sum is positive, hence at least two for even m (take m divisible by four as in V83). A swap changes the sum by 0 or ±2, and the sign of the squared change relative to the reference reveals which. A second connected two-star graph recovers relative signs, giving the split in O(N) probes. For the hard family a miss eliminates only the queried split. Deterministic worst-case identification needs C(N,m)/2−1 probes. The public calibration deliberately exposes a weakness of exact change counts. It does not settle optimal effort inside V84's narrower sign promise.

## D · Direction of time from positions alone

Use V84's walk on L=2N+1 sites, with N=2m jump magnitudes. From a uniform start jump by ±i with probability (1±(θ s_i+η h_i))/(2N), for small parameters and centered score lists. Time reversal flips both parameters. At zero every distinct ordered site pair has probability 1/(2NL). A fixed sensor now colors each position. The observer sees its successive colors, without jump direction or magnitude.

Given any balanced split C of magnitudes, color the origin 0. For every i color +i by 1 if i belongs to C, otherwise color −i by 1. Color the opposite sites 2. The color sizes are 1,N,N. Put A=Σ_C s_i/m and B=Σ_C h_i/m.

The derivative of the 0 to 1 pair probability is (A,B)/(2L). Derivatives are antisymmetric with zero row sums by stationarity. On three colors this leaves one circulating flow, so all three forward edges have this derivative and reverse edges its negative. Baseline probabilities on the three edges are 1/(2L), N/(2L), 1/(2L). Summing derivative outer products divided by probabilities gives

    reported Fisher matrix = (A,B)ᵀ(A,B)/N.

Thus refitted information is exactly V84's direction-assisted binary-split value divided by N. All 35 sensor choices were checked by summing transitions directly on 17 sites. The coloring uses the oriented geometry of the ring at design time. A single fixed coloring need not reveal the whole table.

**Two colors have a sharper limitation.** No binary position coloring gives nonzero first derivatives at zero for any finite word length in this walk. Write the zero-parameter kernel as (J−I)/(2N), with J the all-ones matrix. It preserves functions constant within colors, as do the diagonal color masks. Differentiating any word probability inserts one skew-symmetric, zero-row-sum matrix between vectors constant within colors (also on the left by symmetry and a uniform start). Such vectors lie in the span of the constant and one indicator. The resulting bilinear form vanishes. Hence three colors are minimal for a nonzero local signal here.

This does not imply full reversibility of the binary process. For N=8 take s=(1,1,−1,−1,1,1,−1,−1), η=0, and color sites {0,1,4} by 0, the rest by 1. The probability of 0010 minus that of 0100 is exactly 48θ³/(17·16³). To reproduce the finite calculation, start with the first color indicator and at each subsequent color sum over different preceding sites with factor (1+θ σ s_i). Sum the final coefficients and divide by 17·16³. The coefficient difference before division is (0,0,0,48). Thus even a sensor with zero local Fisher information can detect a time arrow away from the origin. No global failure of estimation is claimed.

## E · Selecting the observation alphabet

Consider the eight-state V82 sign target r=(1,1,1,1,−1,−1,−1,−1). Compare U₁ spanned by h=(1,1,1,−3,−1,−1,−1,3) with U₂ the whole centered complement of r (dimension six). Their full information is one. On every binary split both indicate just the target sign split. Indeed a subset with h-sum zero containing neither or both exceptional sites must have equal numbers from the two halves. With exactly one exceptional site it must be its entire sign half. For U₂ the projection formula in A gives zero unless the report determines r.

A three-label report with cells {0,1,2}, {3,4}, {5,6,7} using zero-based indices gives 12/17 for U₁ and zero for U₂. On these cells the means of r are 1,0,−1 and those of h are 1,−2,1/3. Their weighted squared norms are 3/4 and 17/12, their inner product 1/4. Subtract (1/4)²/(17/12) to obtain the value. Exhausting 127 binary and 966 ternary unlabelled partitions confirms that three labels are necessary and that 12/17 is the largest ternary difference. The search chooses a report distinguishing two supplied explanations, not a universal discovery language.

## Reproduction and handoff

Run python3 diagnostics/recovery85.py for the alphabet search and noisy certificates. Run python3 diagnostics/check85.py for full replay, including the eight-state visibility comparison and the direct walk calculations. The first walk test reused a previous example's score arrays and failed. The corrected test computes the expected value from the local eight jump scores. The proofs apply to the stated finite local models. No novelty claims.

Next questions in order of interest.

1. When do all three-label measurements identify the nuisance subspace, and can two distinct spaces still agree on every such measurement?
2. Can the first nonzero reversal coefficient of a binary position sensor be delayed to any odd order, and what structural conditions control it?
3. Can an active procedure choose measurements by how much they separate remaining explanations and certify its own error without a known normalization?
