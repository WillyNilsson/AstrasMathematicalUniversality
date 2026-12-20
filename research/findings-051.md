# Round 51 · What changes when the observer can randomize or wait?

Research draft for independent review. Exact stationary word laws, with emissions on hidden transitions. No claim of novelty or Lean verification. A fixed channel uses the same conditional output probabilities at every time with independent fresh randomness. Observers supply separate laws. A scheduled sensor may change the rule between positions.

## DELAY-051 · Polynomial cost for deterministic observers

**Claim.** For k≥4 letters, there is a strictly positive model with iid hidden states in which every fixed deterministic relabelling to fewer than k letters gives independent draws, yet the complete output distinguishes playback direction. Its first departure from uniform iid and first asymmetry have length n=k(k−1)/2. Exactly n states are needed for its specified initial laws.

List every unordered pair once as an oriented edge (i,j), i<j, on letters 0 through k−1. Put (0,1) first and (2,3) last. Use lexicographic order between these except for k=4, where the full order is 01,02,03,13,12,23. Define

    P = ⊗_{(i,j) in order} (e_i − e_j).

Each slot is centered. Every proper deterministic relabelling merges some pair, killing its factor. The reverse tensor has disjoint support from P by the first and last pairs. We use P itself for the deviation. Its antisymmetric part determines the arrow.

Here is a self-contained positive realization. Use indices s=0,…,n−1 cyclically. For each letter a let B_a have entry δ_{ai}−δ_{aj} at (s,s+1 mod n) for pair s, zero elsewhere. Start and end at coordinate zero, writing E for its diagonal projection. Use M_a=E/k+t B_a. Conjugate by S with first column ones and remaining columns e_i−e_last for i=0,…,n−2. Its inverse has first row uniform and remaining rows e_iᵀ minus that uniform row. The baseline becomes 1/(kn) in every entry. Each conjugated correction before scaling has magnitude at most n, as each summand is bounded by one. Thus t=1/(2kn²) suffices for strict positivity. The sum over letters is the uniform reset matrix and the endpoints become the uniform row and ones column.

Expanding the product shows the probability of a word is the sum over tilings by single letters of weight 1/k and consecutive length-n tiles of weight t^n P(tile). Only complete trips around the cycle return to the baseline. A fixed channel K replaces the singleton law by the transformed uniform law and P by K^{⊗n}P, with K acting on columns. Thus every deterministic reduction gives iid output at every length. At length n the gap from reversal is t^n(P−rev P). These signed terms are contributions to a positive law.

For any r-state match of the prescribed initial laws subtract the one-state uniform iid source by direct sum. The resulting signed representation has dimension r+1. Its concatenation matrix on prefix lengths 0,…,n and suffix lengths n,…,0 has zeros above the block diagonal, with rank one at each diagonal block since P is a product. Selecting one nonzero entry per diagonal block gives a nonsingular triangular minor of size n+1. Hence r≥n. Among nonzero pure product tensors, this delay is also shortest for hiding the **deviation** under every pair merge. Each factor that vanishes under a merge is proportional to that pair's contrast and covers only one pair.

**Limits.** This rules out a universal exponential state lower bound for deterministic invisibility with unrestricted delay. It leaves the unrestricted-delay stochastic version open. It does not improve the earliest lengths in round 50. Its amplitude guarantee is very small.

### Exponential lower bound near the earliest possible length

Suppose a nonzero length-l tensor H vanishes after every pair merge, with m=k−1. It may be a deviation or a reversal difference. Write s=max(0,2m−l). For the cut ranks r_j,

    Σ r_j ≥ 2^s + l−s.

Every nonzero word must use at least m distinct letters since merging two absent letters would preserve its entry. If a nonzero word uses exactly m, at least s of its positions have letters that occur only once. Fix all other positions and restrict the s selected indices to those s letters. Repetitions now force zero, since two letters are missing. Exchanging any two selected positions negates the coefficient by merging the corresponding two letters and discarding the two repeated preimages. The restriction is a nonzero alternating tensor. At cuts after j selected positions its ranks are binomial(s,j) by the disjoint subset decomposition of permutations. These are submatrix ranks of cuts of H. The other l−s cuts contribute at least one each.

If all nonzero words use k letters, use any nonzero word. At least 2k−l positions are singletons. Repetitions in the restriction are zero by the stronger support assumption. The same proof applies. When s=0 only the trivial bound is needed.

For a first deviation from iid subtract one from the displayed sum to bound the required state count. For a first reversal gap divide by two and round up, using the direct sum with the reversed representation. In particular l≤(2−δ)m forces at least exponential growth in m for fixed 0<δ≤1. This bound needs only deterministic merges. The regime between this length and the quadratic construction remains unresolved.

## KERNEL-051 · Exact fixed-length descriptions of invisible tensors

Work over real vector spaces. A length-l signed array H is invisible for a class of channels when every pushforward vanishes. This tests each length separately. Realizing a consistent family of probability laws is a further constraint.

**Deterministic.** For each partition into at most q cells, form the incidence map with one row per cell. The invisible subspace is the intersection of kernels of their l-fold tensor powers. For q=k−1 one need only intersect over pair merges. Equivalently for each pair i,j the tensor must belong to the sum of tensor subspaces with span(e_i−e_j) in at least one slot and arbitrary factors elsewhere. This follows by choosing a basis starting with the kernel vector of the merge. Intersecting these sums need not reduce to single products. The alternating example of round 50 is a warning against that inference.

**Randomized.** Split the letter space into a fixed unit-mass vector and V, the zero-sum subspace. Decompose H by the subset of slots in V. For a component with h contrast slots, identify it with a tensor on V. Its complete invisibility under all fixed q-output stochastic channels is equivalent to membership in the span of tensors alternating in some q of those h slots, with all other slots arbitrary. When h<q the only such component is zero.

To prove this choose the unit-mass vector uniform. Channels sending it to the output uniform vector realize arbitrary sufficiently small maps L from V to the zero-sum output space of dimension q−1, by perturbing the uniform channel. Slot subsets then separate. Polynomial continuation gives the test L^{⊗h}H_component=0 for all linear L. Conversely this implies invisibility for every channel, even if its image of uniform is nonuniform.

For completeness the standard multilinear determinantal argument is as follows. View the tensor as a multilinear polynomial in h covectors, the columns of a matrix. The test says it vanishes whenever these columns span dimension at most q−1. By the classical generic determinantal ideal theorem the vanishing ideal is generated by q-by-q minors. The real version follows by substituting products of two real rectangular matrices, then extending the zero polynomial to complex coefficients. Taking the component of degree one in each column leaves products of minors and multilinear factors in the unused columns. These are exactly the stated alternating spans. The reverse implication follows immediately by dimension. This step invokes an established theorem externally. It does not supply an elementary proof or formal verification of it.

For k=3, q=2 on fully centered tensors with h≥2, deterministic blindness has dimension 2^h−3. Indeed the three nonconstant binary partitions test a binary homogeneous polynomial at the projective directions (1,0),(0,1),(1,1) in contrast coordinates. The evaluations are independent, as seen using x^h,y^h,x^{h−1}y. Randomized blindness has dimension 2^h−(h+1) since all directions are tested. Already at h=3 the dimensions are five and four.

## MENU-051 · What extra access is necessary?

For the delayed product family a fixed binary stochastic sensor with distinct probabilities of reporting one on all letters produces a nonzero centered block. It detects dependence. Every such transformed block is a scalar times (1,−1)^{⊗n}, hence reversal symmetric. Reflecting tilings proves exact reversibility at every length. In contrast a fixed ternary sensor can use distributions (i,i²,k²−i−i²)/k². The endpoint contrasts have different slopes, all contrasts are nonzero and the transformed product cannot equal its reverse. Three is the minimum fixed stochastic output count for detecting direction in this family.

For a menu of b deterministic binary settings, even with feedback, if 2^b<k then two letters have identical code vectors across the whole menu. The transcript is a processing of a proper fixed relabelling and cannot distinguish the two source laws. Conversely ceil(log₂ k) settings suffice with a preset schedule. Assign integer codes 0,…,k−1, swapping codes of letters 3 and 4 for k≥5. At each position query the least significant bit on which that pair differs. The all-ones event has a nonzero forward perturbation. For k≥5 the first query merges the reversed first pair (2,3). For k=4 the fifth query splits 12 and merges 02. In either case the reversed perturbation is zero.

For two stochastic binary settings ask at position one if the letter is 0, and later report one with probability i/(k−1) on input i. Again only the forward perturbation survives on the all-ones event. One setting cannot distinguish orientations as proved above. Both thresholds count available rules, assuming a known starting index, fresh private randomness, and outputs alone. The very same schedule is applied to both hypotheses. No data-dependent rule choice is needed.

## NOISE-051 · Leakage and statistical limits

For a fixed channel K let D_ij be total variation distance between output distributions on inputs i,j. At the onset length n the distance to the iid output reference is exactly

    (2t)^n / 2 × Π_{i<j} D_ij.

This follows from multiplicativity of the entrywise 1-norm of a product. Distance to reversed output is at most twice this quantity, with equality if endpoint contrast supports are disjoint. The same formula for distance from the baseline holds for a fixed schedule with its respective channel at each position. One nearly merged pair with D≤ε suppresses the signal by at least that factor. Relative to the identity channel, shifting each input to uniform noise with probability η attenuates the onset gap by (1−η)^n.

For k≥5 keep letters 0 through k−2 distinct and send the last letter to 0 with probability 1−x or to 1 with probability x. The product of distances is x(1−x). The first and last contrast supports remain disjoint. Thus randomizing one ambiguous label can expose direction at first order in x. This is observation of oriented signal already in the source.

For N independent onset windows with one-window playback distance Δ, product total variation is at most 1−(1−Δ)^N by independent coupling, hence optimal equal-prior accuracy is at most (1+min(1,NΔ))/2. This bound concerns independent windows. In this iid hidden model leaving one unused reading between windows suffices. It gives a necessary sample count and is generally loose. No uniform all-length bound for arbitrary perturbations is asserted.

### Reproduce

Run python3 diagnostics/check51.py with the standard library. Exact checks cover positive stochastic models for k=4 through 8, selected word prefixes versus the tiling recursion, all pair merges, deterministic and stochastic schedules, ternary separation and leakage products. The script also enumerates every ternary relabelling of four letters. The checks do not certify the determinantal theorem or a universal lower bound. No performance benchmark this round.
