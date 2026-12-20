# Round 49 · Unbounded hidden-state cost of combining binary observations

Research draft for independent review. No formal verification or priority claim. All observers use a fixed deterministic relabelling of a common output alphabet at every time. They see separate recording laws, without a synchronized joint sample. A local model may depend on the relabelling. A global model must use the same underlying output law for all of them.

## Context and assumptions

The supplied Codex Vault review of rounds 44–47 contributes two useful deductions. In round 47's folded construction, with d half the sum of cut ranks, alphabet size k and first difference length n, the sufficient small-amplitude condition is λ‖G‖_F < (2kd)^(−n) for λ>0. Orthonormal prefix bases make each link a contraction. Splitting the even alternating planes with square-root coefficients or halving the odd central slices preserves that bound. With at most two blocks per row and column of blocks, each perturbation has operator norm at most two. The uniform baseline 1/(kd) then dominates the rescaled perturbation. This is a sufficient positivity guarantee, not an optimal threshold.

The second deduction is the key here. In the stationary edge-emission model, independent identically distributed (iid) hidden states require the first reversal gap to sum to zero in every letter position. Summing out one time splits the word probability into a product of the shorter probabilities on either side. Conversely, for sufficiently small amplitude, centering in every position makes all round 47 link sums vanish, including the center blocks by full column rank. The folded model then has a uniform reset transition matrix. In particular with two output letters, full centering puts a tensor in the tensor power of a one-dimensional contrast space, hence it is symmetric under reversal. There can be no first binary gap for iid hidden states. These are deductions from the supplied review. The family below has a direct construction and needs no small-amplitude assumption.

## VIEWS-049 · The full recording law can be locally simple

Choose d≥2. Let X_t be iid uniform on {1,…,d}. At time t flip an independent fair coin. Output A_{X_t} on heads and B_{X_{t+1}} on tails. Use 2d distinct symbols. This is a stationary d-state edge-emitting model. Hidden states are independent, while adjacent outputs can share one hidden draw.

**Local upper bound.** For any q-label map f, write a_i=f(A_i), b_i=f(B_i). Take new iid hidden states Y_t=a_{X_t}. On heads output Y_t. On tails sample from the conditional law of b_X given a_X=Y_{t+1}. Zero-mass states can be omitted. This uses at most min(d,q) states. Conditional on the entire Y sequence the residual b variables are independent across indices, and each occurs only once as a potential tail output. This proves equality of all word probabilities, including their time dependence.

**Sharpness for one view.** For q≤d partition the d indices into q nonempty classes and give both symbols of each index its class label. If p is the class distribution, the consecutive-pair matrix is

    J = (3/4) p pᵀ + (1/4) diag(p).

Only a tail followed by a head shares a draw. This matrix has rank q. In any r-state edge-emitting model J_ij=π M_i M_j 1 factors through r coordinates. Therefore this view requires q states. For q≥d use d classes. The worst individual minimum is exactly min(d,q).

## JOINT-049 · A common model needs d states even for binary views

Take the paired index classes above with all d indices distinct, then record binary membership in a subset S of indices. From the probability of two consecutive ones recover Q(S)=1_Sᵀ J 1_S. Singletons and pairs determine the symmetric part of J by polarization. In this example J is positive definite of rank d. If another model gives the same readings, the symmetric part of its index pair matrix J' equals J. A nonzero vector in the kernel of J' would have zero quadratic form, contradicting positive definiteness. Hence rank J'=d and the common model has at least d states. The explicit construction attains d. This argument needs only d(d+1)/2 binary probes and length-two probabilities. A second proof below uses no prior pairing of the output symbols.

Thus even all individual binary laws, each reproducible with at most two iid states, require d states jointly. The number of original symbols grows with d. For each d the observations are globally consistent. The obstruction is to a common model below a specified state budget. Ordinary compatibility of probability data alone cannot detect this budget violation.

**Stability under uniform error.** Suppose a common r-state model matches every paired-index subset's lag-one indicator covariance to within ε. Then

    r ≥ d(1−32ε).

Write C=(I−11ᵀ/d)/(4d) for the target covariance matrix, C' for the candidate and D=C−C'. Both row and column sums vanish. The standard centered pair factorization C'=L(I−1π)R gives rank at most r−1. For r<d choose an extreme point x of the intersection of ker C', the zero-sum subspace and the cube [−1,1]^d. The subspace has dimension at least d−r, so at least d−r coordinates have magnitude one. Otherwise a nonzero feasible perturbation fixing all saturated coordinates would work in both directions. Thus xᵀDx=‖x‖²/(4d)≥(d−r)/(4d).

Replace D by its symmetric part for quadratic forms. For any subsets A,B twice the mixed form on their indicators is the sum of quadratic forms on the union and intersection minus those on both set differences. Hence its absolute value after division by two is at most 2ε. Writing z=(x+1)/2 as the integral of its threshold indicators gives |zᵀDz|≤2ε. Centering gives |xᵀDx|≤8ε, proving the bound. This uses all subsets for the uniform guarantee. It concerns population covariance errors and gives no sampling confidence bound.

## ARROW-049 · Recoverable complexity with invisible direction

Let P=I−11ᵀ/d. In A,B order the full pair matrix J_full has baseline 11ᵀ/(4d²) in every block, with an additional P/(4d) in the B,A block. Its skew difference G=J_full−J_fullᵀ has rank 2(d−1), and the forward/reverse total variation distance is (d−1)/(2d). Indeed the entrywise absolute sum of P is 2(d−1). The global pair law has rank d. Its symmetric part has rank 2d−1, with eigenvalues 1/(2d) on constants, zero on the A versus B contrast and ±1/(8d) on paired zero-sum modes. All binary subset pair readings over the full alphabet recover this symmetric matrix, so rank at most 2r for a candidate symmetric part once again forces r≥d.

Every binary view is reversible at every length by the iid argument. The full source and its reversal give exactly the same labelled binary laws, although their directional gap is nonzero. Thus these data certify a minimum dimension without fixing the time orientation. One ternary mapping isolating B_i and A_i and pooling all other letters distinguishes those two alternatives since the corresponding entry is (d−1)/(4d²). This does not identify a unique mechanism among all possible models.

**Directional differences only.** Every ternary view's pair gap also fits at most two iid states. Encode its three symbols as 0,e_1,e_2 in the plane. Let U,V encode f(B_X), f(A_X) on a common draw. The circulation on e_1→e_2 is

    h = E det(U−U',V−V') / 8

with an independent primed copy. This follows by antisymmetrizing the shared-draw covariance with weight 1/4. The determinant of two triangle edge vectors has magnitude at most one. Hence |h|≤1/8. A fair two-state iid chain on edges 00,01,11,10 emitting labels 0,1,1,2 respectively realizes 1/8, by merging adjacent vertices of the balanced four-cycle. Reflection and independent uniform refresh give every smaller magnitude. All ternary gaps together recover G by isolating pairs. Since a centered candidate pair matrix has rank at most r−1, its skew part has rank at most 2(r−1). Thus the minimum common size for these directional differences alone is also d. Ternary full laws may require three states.

## TEST-049 · Independent finite calculation

Prediction before testing: direct enumeration of hidden indices and endpoint coins must equal the compressed recursion for every tested word and relabelling. Classical pair rank provides a separate dimension lower bound. Failure is any exact discrepancy or a mismatched rank. The two probability calculations share the family definition and the relabelling. One enumerates complete tapes and then relabels, the other uses only the joint histogram of A and B labels. No numerical fitting or tolerance is used.

| d | Output labels | Word length | Maps | Mismatches | Maximum pair rank |
|---|---|---|---|---|---|
| 3 | 2 | 5 | 64 | 0 | 2 |
| 3 | 3 | 4 | 729 | 0 | 3 |
| 4 | 2 | 4 | 256 | 0 | 2 |

Of 729 ternary maps, 444 retained a nonzero pair gap. Exact elimination also checked full pair, skew and symmetric ranks for d=2 through 12, including reconstruction using only singleton and pair binary subsets of the 2d symbols. There are 1,049 maps and 11 dimension checks. Run python3 diagnostics/check49.py with the standard library. These are independent calculations within one script, not independent human review. They do not prove the all-length or uniform-error arguments. The benchmark draws on the classical matrix rank bound for hidden models. The general construction and its relation to prior work require literature review.
