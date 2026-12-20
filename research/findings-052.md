# Round 52 · The cost of hiding from randomized sensors

Draft for independent review. Exact population laws, finite alphabets, real linear algebra. The lower bound, constructions and decision problem below have distinct assumptions. No Lean verification or claim of priority.

## SPAN-052 · A rank bound independent of the chosen delay

**Claim.** Take a stationary d-state edge-emitting process on k≥3 symbols. Suppose every fixed memoryless stochastic channel with k−1 outputs, independently sampled at every time, makes the process reversible, while the full process has a first nonzero reversal difference H at length n. Put D=2d. Then

    D ≥ n+1,
    D ≥ 2^((k−2)/ceil(log₂ n)),
    log₂ D ≥ (sqrt(4k−7)−1)/2.

In particular no family with polynomially many states in k can do this, even if n is free. If n is polynomial in k, D is at least 2^Ω(k/log k). The unrestricted bound is 2^Ω(√k), leaving open 2^Ω(k). For a first difference from a specified iid baseline with all channels matching that baseline, take D=d+1 instead. Only invisibility of H under the channels is used, along with zero shorter differences for the rank budget.

### Multilinear lemma

For a nonzero multilinear form F on l ordered slots over a common real space E, let m(F) be the smallest dimension of the span of a tuple on which it is nonzero. Let R be the maximum rank of any consecutive prefix versus suffix flattening, including the two rank-one endpoint cuts. Then

    m(F) ≤ 1 + ceil(log₂ l) log₂ R.

Here a slot is one vector argument. The dimension is minimized over actual tuples, not just coordinate words.

**Proof.** Split the slots into two nonempty consecutive groups. Write m=m(F). First restrict the common space to the span of a witnessing tuple of dimension m. This preserves m and cannot increase any cut rank. Minimize s+t among nonzero evaluations where the left arguments span dimension s and the right arguments dimension t. Necessarily s+t≥m. If either s or t is at least m, keeping that side loses no dimension. Otherwise put c=s+t−m, a=m−t and b=m−s. Thus s=c+a, t=c+b, m=c+a+b.

We prove the rank of this cut is at least binomial(a+b,a). The key point is that the two spans can be positioned generically. Fix coefficients expressing the original arguments in independent bases of the two spans. Evaluation with these fixed coefficients is a nonzero polynomial in the s+t basis vectors. Choose the vectors so the combined span has dimension at least m while retaining nonzero evaluation. This is possible by multiplying by a nonzero m-minor polynomial and separate full-rank minors. Within this space the selected spans intersect in exactly c dimensions.

Choose a basis adapted to their intersection, followed by their disjoint complements. Reexpress the nonzero tuple in that basis. For every a-subset I of the a+b complement indices form a row tuple using the c common indices and I, and a column tuple using the c common indices and the complement of I, with the same within-side coefficients in fixed order. Allow the m basis vectors to vary together. Each diagonal evaluation is a nonzero polynomial since a permutation can restore the witnessing tuple for that particular I. Their finite product times the basis determinant is nonzero, so there is one basis making all diagonal entries nonzero simultaneously. For I≠J the row for I and column for J omit an index of J outside I. They span fewer than m dimensions, hence the cross evaluation vanishes. This diagonal matrix factors through the chosen cut, proving the rank bound.

Since binomial(a+b,a)≥2^min(a,b), at least one of s,t is ≥m−log₂ R. Fix the opposite arguments at the nonzero tuple and retain that side. The resulting form has minimum span exactly the retained dimension, since any smaller witness would contradict the original minimum of s+t within the restricted space. This argument also covers s≥m or t≥m. The subproblem has cut ranks at most R, because the other slots are contracted entirely on one side of each surviving cut. Split into nearly equal halves each time. After at most ceil(log₂ l) steps the remaining nonzero one-slot form has minimum span one. Summing the losses proves the lemma.

### From channel blindness to the bound

View H as a multilinear form on n test functions on the k letters. The row space of any channel to k−1 labels contains the constant function. Every tuple spanning ≤k−2 dimensions lies in a subspace of dimension ≤k−1 containing constants. Such a subspace is contained in the row space of a stochastic channel. Indeed take k−2 functions completing the constant to a basis of a hyperplane, add small multiples of them to the first k−2 uniform rows and subtract the sum of those perturbations in the last row. All entries stay positive and columns sum to one. Invisibility annihilates all tuples in that row space by multilinearity. Thus m(H)≥k−1.

The signed word series for reversal has a representation of dimension 2d by direct sum of the forward matrices and the transposed matrices with endpoints exchanged. The iid comparison costs one extra coordinate instead. Concatenating prefixes of lengths 0 to n with suffixes of lengths n down to 0 gives a block matrix of rank at most D. Its blocks above the diagonal vanish. Selecting nonsingular minors on all diagonal cuts proves their ranks sum to at most D. Hence D≥n+1 and D≥R. Apply the lemma and use ceil(log₂ n)≤log₂ D+1 to obtain all three inequalities. The proof does not transfer to deterministic merges, whose row spaces cannot be chosen freely.

## COVER-052 · Intermediate deterministic trade-offs

For any family of symbol subsets B of sizes ≥2 covering every pair, take one alternating tensor of order |B|−1 per block. It is the alternating product of the independent contrasts e_i−e_anchor on B. Concatenate these tensors by tensor product to obtain H. Every deterministic proper reduction kills a factor because it merges a covered pair. All slots are centered. Choose distinct first and last blocks, so reversal changes the tensor. Indeed the column spaces at the first slot and reversed last slot are the contrast spaces supported on those blocks, which are different. This gives a first asymmetric block of length

    n = Σ_B (|B|−1),       d = Σ_B (2^(|B|−1)−1).

Here d is exact for matching uniform iid shorter laws and the chosen length-n deviation at sufficiently small nonzero amplitude. For clarity, each alternating factor has cut ranks binomial(|B|−1,j), by grouping permutations by the subset on the left. At boundaries rank is one. The total cut sum minus one is d. The previous triangular argument proves necessity. For sufficiency use the round 50 construction with spaces of residual suffix functions at cuts 0 through n−1, letter restriction to the next layer with the final scalar identified with the initial tensor. The sum of the restriction matrices vanishes by slot centering. Add a uniform one-letter loop on layer zero and scale all restrictions by a sufficiently small positive t. Conjugate the zero-layer coordinate to normalized ones. The baseline becomes strictly positive and the sum over symbols is the uniform reset matrix. Every complete excursion contributes t^n H and every singleton the uniform probability. A proper reduction kills each excursion, giving iid output at every length.

For a simple interpolation, partition into g≥3 groups of sizes at most b and take every union of two groups. Each symbol occurs in g−1 blocks and n=(g−1)k−binomial(g,2). For roughly equal groups with b of order log k this gives n=O(k²/log k) and polynomially many states. For b=1 it recovers the round 51 quadratic construction.

For k=24, equal group sizes give these exact costs for the indicated initial laws.

| Group size | Groups | First asymmetry length | States |
|---|---|---|---|
| 1 | 24 | 276 | 276 |
| 2 | 12 | 198 | 462 |
| 3 | 8 | 140 | 868 |
| 4 | 6 | 105 | 1,905 |
| 6 | 4 | 66 | 12,282 |
| 8 | 3 | 45 | 98,301 |

These are achievable points, not a proof of an optimal frontier. Against randomized channels, a single block of size k gives exponential cost and the usual reversal parity issue. Round 50 handles that issue by an extra contrast when needed.

## FEED-052 · What feedback changes

Fix two source laws and allow passive sensing, so actions affect only the recorded readings. For any deterministic adaptive policy, each transcript has the same probability as that transcript under the fixed sequence of settings along its branch. Thus if every fixed sequence gives identical laws, feedback cannot create distinguishability. Randomized policies follow by conditioning on independent coins. This is an exact zero-signal statement. Quantitative advantages can be exponential.

**Finite address experiment.** Let N=2^h. Draw a uniform address I in {1,…,N}, reveal its h bits in order and then present one vector X of N signs. Under hypothesis + or −, X_I is fixed to that sign, and the remaining signs are independent fair. Only one binary response to the vector is permitted. The address itself is available for decoding under both policies. This is a finite decision experiment with a large final alphabet, not a stationary constant-alphabet reversal construction.

Feedback reads X_I and succeeds with certainty. Without feedback the best possible single binary rule has total variation

    Δ_fixed = E|Z_1+…+Z_N| / N,

where the Z_i are independent fair signs. For a fixed binary rule g(X) in {−1,1}, the conditional response TV at address i equals |E[g(Z)Z_i]|. Averaging over i, choosing signs to align the correlations, and then maximizing over g gives the displayed expression. Signed majority attains it. Randomization cannot improve the maximum. For even N the value is binomial(N,N/2)/2^N, asymptotic to √(2/(πN)). The advantage ratio in TV is exponential in h. With only coordinate queries the fixed TV is 1/N. The unrestricted binary rule is stronger.

**Partial feedback.** If the setting can depend on one of M messages about I, the exact optimum is

    Δ_M = max_{Σ n_j=N} Σ_j E|Z_1+…+Z_{n_j}| / N ≤ min(1,√(M/N)).

Allow empty groups. Condition on the address partition and apply majority on each group. Randomizing the partition cannot beat a deterministic optimum. The bound follows from second moments and Cauchy–Schwarz. Thus a target TV δ requires M≥Nδ². Here M limits the message reaching the sensor. The decoder still knows the address.

## VALUE-052 · A common operational measure

For fixed source laws P,Q, horizon T and permitted policies C, use

    V(P,Q,T,C) = sup over policies in C of TV(P_transcript,Q_transcript).

Include actions, observed outputs and any accessible coins in the transcript. With equal priors optimal accuracy is (1+V)/2. This is standard binary testing applied to constrained observations. Resolution, schedule choices, memory, feedback and noise enter through C. Inclusion of policy classes gives monotonicity and common post-processing contracts TV. For a single final binary response flipped independently with probability η, with the address unaffected, the address experiment has V=|1−2η| Δ_M. This factor does not generally apply to sequential noisy feedback. A useful inverse quantity is the least budget attaining a chosen V, with the unit of budget specified. There is no claim of a task-independent scalar ordering of all observation systems.

### Checks and remaining questions

Run python3 diagnostics/check52.py with the standard library. The 104 split examples evaluate explicit diagonal minors on overlap patterns for m=2 through 7. The 89 covers test pair coverage and lengths. The 488 feedback cases include exhaustive binary payload rules for N=1 through 4 modulo global sign and exact dynamic programming for 1≤N≤64 with up to eight messages. They are targeted checks and cannot verify the general proof. Review priorities are the minimal span restriction, the simultaneous polynomial choice of a basis and comparison with tensor-train rank literature. The full exponential randomized lower bound and optimal deterministic delay frontier remain open.
