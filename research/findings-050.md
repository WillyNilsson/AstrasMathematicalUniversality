# Round 50 · Time direction invisible under every proper reduction of the alphabet

Research draft for independent review. The claims concern exact stationary word laws. No novelty, Lean verification, physical entropy production or finite-sample guarantee is asserted.

## HIER-050 · Statement

For every k≥3 there is a strictly positive stationary edge-emitting model with iid hidden states on a finite set and k visible letters such that

* every fixed deterministic relabelling into fewer than k labels produces iid readings, with the same law as relabelling independent uniform letters,
* the same conclusion holds for any fixed stochastic channel with fewer than k outputs using fresh independent randomness each time,
* the full law differs from its time reverse. Its earliest asymmetric word length is k−1 for k congruent to 0 or 3 modulo four, and k otherwise.

These lengths are the earliest possible even under the weaker requirement that every fixed proper deterministic relabelling gives a reversible process. The entire collection of separate laws fails to distinguish the example from both its reverse and uniform iid noise.

### Lower bound on length

Let G(w)=p(w)−p(rev w) at any length n. Each proper relabelling pushes G to zero by summing entries with the same observed word. If w omits at least two letters, merge two omitted letters. The observed word has only w as preimage, so G(w)=0. Thus nothing can appear before length m=k−1. At length m only words with distinct letters can contribute.

Merging two letters appearing in such a word proves antisymmetry under exchanging their positions. The merged word has four preimages, and both involving repeated letters have zero gap. Reversing m positions consequently multiplies G by (−1)^{m(m−1)/2}. When this sign is positive, reversal antisymmetry forces zero.

In fact the whole length-m invisible space is a line. Merge a used letter with the unique unused one. The two resulting preimages must have opposite coefficients. Combined with position exchanges this determines all coefficients from one because it permits transpositions in the list of m letters with the omitted letter appended.

## BUILD-050 · The tensor that disappears

Write e_i for coordinate vectors, c_i=e_i−e_k for i=1,…,m and c=c_1. Define

    A = Σ_{permutations σ of 1,…,m} sign(σ) c_{σ(1)} ⊗ … ⊗ c_{σ(m)}.

Every position sums to zero. A fixed channel maps the contrasts into a zero-sum subspace of dimension at most k−2 whenever it has fewer than k outputs. Their alternating product is then zero by linear dependence. This is the exterior-power mechanism. Different channels at different positions need not preserve cancellation.

If reversal negates A, take H=A and n=m. Otherwise take H=A⊗c−c⊗A and n=m+1. In both cases H is centered in each position, invisible under each proper channel and changes sign under reversal. The second choice is nonzero by evaluating in the contrast basis on the list 2,3,…,m,1,1. Its first term is ±1 and the second zero.

### Extending a finite difference to arbitrarily long recordings

We give a general realization for any nonzero tensor H of length n≥2 centered in each position. This step matters because cancellation for one recording length alone gives no all-length guarantee.

For 0≤j≤n let W_j be the space spanned by residual functions H(u · ) on suffixes, as the prefix u ranges over length j. Its dimension r_j is the matrix rank at cut j. W_0 is spanned by H, and W_n consists of scalars. Identify the scalar 1 with H, closing the layers into a cycle. On W_0 through W_{n−1}, a letter a acts by restricting the next argument to a, moving to the next layer. Call the row-action matrices B_a. Their sum vanishes on each layer by centering. The dimension is d=Σ_{j=0}^{n−1} r_j.

Take e the unit column at the initial scalar coordinate and set

    M_a = eeᵀ/k + t B_a.

Start at eᵀ and finish at e. Conjugate every matrix by an orthogonal change of basis sending e to the normalized ones vector. The baseline then has every entry 1/(kd). For all sufficiently small positive t the transformed symbol matrices have strictly positive entries. Their sum is the uniform reset matrix. Thus they define iid uniform hidden states and stationary word probabilities. Equivalently a rational change of basis can send e to the ones column and eᵀ to the uniform row under inverse change.

In the expansion of a product, the baseline is a one-letter loop at layer zero. Every departure must take exactly n successive B steps to return for the first time. Consequently the word probability is the sum over tilings by single letters of weight 1/k and consecutive length-n blocks of weight t^n H(block), multiplying weights inside each tiling. These are signed expansion terms. Positivity is guaranteed by the physical matrices.

Shorter laws are uniform iid and at length n the law is k^(−n)+t^n H. For our alternating examples the reversal gap is 2t^n H. Applying one fixed channel independently at every time acts separately on each tile. If the transformed H vanishes, only the all-singleton term survives at every length. This proves HIER-050. A positive hidden model gives an ergodic process, so long-run frequencies of a distinguishing word and its reverse also separate the two orientations.

## COST-050 · Exact minimum for the prescribed initial laws

Suppose a candidate with r states agrees with the iid baseline at every shorter length and has prescribed nonzero deviation λH at length n. Its difference from the iid source has a linear representation of dimension at most r+1 by direct sum. Put the difference on concatenations into a matrix with row lengths 0 to n and column lengths n down to 0. Blocks above the diagonal vanish. A maximum nonsingular minor at each diagonal cut gives a joint nonsingular minor of size Σ_{j=0}^n r_j. Hence r≥Σ r_j−1=d, attained by the cyclic construction at sufficiently small λ=t^n. This also proves minimality for the whole constructed law. This cost differs from round 47, where only reversal differences were prescribed and shorter symmetric laws were free.

For A the cut ranks are binomial(m,j). In the contrast basis group permutations by the subset in their first j places. Each subset contributes a nonzero rank-one block, and distinct subsets have disjoint row and column supports.

For H=A⊗c−c⊗A the two outermost ranks are 1, the next pair m, and r_j=binomial(m+1,j) for 2≤j≤m−1. Indeed, writing V for the m-dimensional contrast space, the two summands at such a cut have column spaces Λ^j V and c⊗Λ^{j−1} V, respectively, in their alternating tensor embeddings. Their intersection is zero. An alternating tensor supported only on words beginning with basis letter 1 vanishes by swapping that letter with another. The row spaces are likewise disjoint by the last-letter argument, so the ranks add. At j=1 the first term alone has full column span V and the two row spaces are still disjoint, giving rank m. Reversal gives the opposite cut. The contrast embedding is injective, preserving these ranks.

Thus d=2^(k−1)−1 when n=k−1 and d=2^k−3 otherwise. This is the cost of the specified construction and initial laws. We have not minimized across all possible invisible laws in the second case. For n=k−1, if every proper view is iid with the uniform pushforward law, the same merge argument applied to the deviation from uniform forces all earlier deviations zero and the length-m deviation onto the alternating line. Hence the lower bound is universal there for a nonzero length-m deviation.

## ACCESS-050 · What restores identifiability?

With separate fixed channels the two orientations and the iid reference remain indistinguishable regardless of the number of views or recording duration. With b synchronized deterministic binary sensors the joint letter has at most 2^b values. Thus ceil(log₂ k) are necessary and sufficient for this family. Below that threshold the combined channel annihilates H. At the threshold use distinct binary codes for all k letters. This recovers the visible law, without identifying a unique hidden mechanism.

A single time-varying yes/no test also suffices to distinguish a known pair of orientations. At position i ask whether the letter equals w_i for a word w with H(w)≠0. The all-yes event has probabilities differing by 2t^n H(w). Repeating this schedule on disjoint blocks permits frequency estimation for the constructed mixing source. This test assumes a synchronized schedule and a chosen witness word. For comparison of the two source laws the same schedule must be used under both hypotheses.

## Synthesis of rounds 43–50

| Round | Mathematical question | What the argument controls |
|---|---|---|
| 43 | Which differences survive a sensor? | Relative entropy chain rule with a term for sensor orientation |
| 44 | Can the sensor introduce time direction? | Three internal states suffice and two cannot for stationary binary edge output |
| 45 | How late can a first reversal gap appear? | At most 2d−2 for d states, attained for binary d≥3 |
| 46 | How complex can the first discrepancy be? | Sum of cut ranks bounded by the joint linear dimension |
| 47 | How small can the realizing model be? | Half the rank sum at small amplitude when only the first reversal difference is fixed |
| 48 | Can simple views force a larger common model? | Four-cycle obstruction for directional pair differences |
| 49 | Can the difference in state costs be unbounded? | Binary laws costing at most two locally can require d states jointly |
| 50 | Can all smaller views miss the same difference? | Each proper fixed channel sees iid output even jointly as a collection of separate laws |

The last two rounds separate two phenomena. In round 49 the collection forced a large state count but hid orientation. Here the collection is compatible with a single iid source, hiding both the direction and the need for additional states. This depends on the permitted observations. Rank bounds are properties of the prescribed data, and uniqueness up to similarity applies to minimal linear representations of a full law.

### Targeted checks

Run python3 diagnostics/check50.py with the standard library. Exact sparse elimination checks the cut ranks for k=3 through 8 in contrast coordinates. For k=3 through 6 the script constructs rational positive reset models, checks selected nonzero coefficients (up to 32 per size) and longer doubled words against tilings, and checks all 34 pair merges by propagating reachable spans through a complete cycle. There are six size cases and 34 merge cases. The stochastic-channel proof is algebraic. No external benchmark or literature review this round.
