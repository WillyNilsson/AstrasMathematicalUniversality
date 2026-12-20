# Round 63 · Which symmetries determine a metric?

Draft for independent review. V61–62 supply the linear symmetry solver and spectral interpretation. Classical ingredients include the determinantal rank loci, orthogonal invariance, elementary symmetric polynomials, least squares and singular value truncation. No priority claim or Lean verification.

## METRIC-063 · A change at the largest minor size

Let X be a real m by n matrix with m,n≥3. Let S_k(X) be the sum of squares of all k by k minors, 2≤k≤min(m,n). Suppose scalar coordinates are mixed by an unknown invertible map T. Given the full represented Lie algebra of linear flows preserving the **value** of S_k, solve

    AᵀG + GA = 0 for every generator A,   G=Gᵀ.

These equations ask for a constant metric invariant under those flows. The distinction between exact values and preservation of the zero set is essential. The latter allows arbitrary scalings.

**Claim.** For k<min(m,n) the positive definite solutions form exactly the ray of T^(−ᵀ) T^(−1). At k=min(m,n) there is no positive definite solution. Thus the order-two measurement can supply the metric up to a scalar in all these shapes. This assumes the order-two symmetry information is actually available.

**Argument.** Return to unshuffled coordinates. Every exact linear generator L preserves the rank ≤ k−1 zero set under its flow. For rank k−1 X and left and right null vectors a,b one therefore has aᵀL(X)b=0. In adapted coordinates differentiate an order-k minor bordering the invertible leading block. For rank-one X=uvᵀ and nonzero a⊥u, b⊥v, approximate X by rank k−1 matrices keeping a,b null. Extend u and v inside the two perpendicular spaces by k−2 independent vectors each and add small multiples of their paired outer products. Thus the constraint holds at rank one too.

Consequently L(X)=UX+XV as in V61. Explicitly L(E_ij) is supported on row i or column j. Testing a sum of two source rows with a single column shows that coefficients to other columns in the same row are independent of the source row. The transposed test handles columns. Subtract these left and right multiplications. The remaining entrywise multipliers d_ij satisfy d_ij+d_ab=d_ib+d_aj by testing (e_i+e_a)(e_j+e_b)ᵀ with the two difference vectors. Hence they too come from left and right multiplication.

The skew parts of U,V preserve S_k by orthogonal invariance (Cauchy–Binet). Diagonalize both symmetric parts by orthogonal changes. On a partial permutation with k ones the infinitesimal value condition forces the sum of the k selected row eigenvalues and k selected column eigenvalues to vanish for every choice. If k is smaller than both dimensions, exchanging one index forces each list to be constant. The constants cancel. Thus the strict algebra consists of the two skew actions. A symmetric invariant form is diagonal in the entry basis since rotations by π flipping two rows or two columns separate any pair of distinct entries in dimensions at least three. Quarter turns equate its diagonal entries. Conversely the Euclidean metric works. At the largest k one entire side is selected. Determinant-one stretching of that side preserves every squared minor but expands some nonzero vector, precluding a positive invariant form. In fact the rotation argument forces even a symmetric solution to be scalar, so only zero survives.

**What is identified.** V62 used the larger zero-set algebra and a metric to recover singular values. With both represented algebras in a common coordinate system the present calculation supplies the metric up to scale for interior k. Thus normalized squared singular values and relative compression errors are identified. Absolute scale requires calibration. If the normalization of S_k is known, evaluate it on one nonzero-order-k sample and compare with e_k of the reconstructed squared singular values. Scaling the metric by c scales the latter polynomial by c^k. The strict generator list alone cannot distinguish overall scales.

The diagnostic derives generators from the polynomial, transports them by a known invertible mixing for validation, and supplies only the resulting operators to the metric solver. Coordinate stretches followed by rational block reflections test nonorthogonal mixing. The two maximal-minor controls (3 by 3 and 3 by 4, k=3) give zero-dimensional solution spaces. The 4 by 4 k=3 and both smaller k=2 tests yield one-dimensional spaces matching the transported metric. This tests identification under a full exact symmetry input. It does not learn the generators from noisy samples.

## PATCH-063 · Different local observations on overlapping patches

A basic sheaf example assigns a vector of real values to each observed subset of matrix entries and restricts to overlaps by coordinate projection. Compatible reports glue to a unique matrix if the patches cover all coordinates. This is a coordinate sheaf. Arbitrary restriction maps are outside this model.

Let y_ij be the average report for each entry, w_ij>0 its observation count, and S the sum of squared deviations from these averages over all reports. For any global matrix X the sum of squared changes to make the reports agree with X is

    S + Σ_ij w_ij (X_ij−y_ij)².

The cross term cancels separately at each coordinate. More generally, for a full-column-rank linear observation map J, observations z and least-squares estimate y, the cost is ‖z−Jy‖² + ‖X−y‖²_(JᵀJ). This Pythagorean identity holds on restricting X to any nonlinear feasible set. With a noninjective map, the second quadratic form becomes a seminorm and unobserved directions remain.

**Nonlinear constraint.** Suppose a global solution must have rank at most r. For separable counts w_ij=a_i b_j, set Y=diag(√a) y diag(√b). The two invertible diagonal transformations preserve rank, so the exact optimal repair cost is

    S + Σ_{i>r} σ_i(Y)².

This is a linear compatibility correction plus a nonlinear low-rank correction. Entrywise whitening by √w preserves rank-one structure for all matrices exactly when w is separable. Necessity follows by whitening the all-ones matrix. For example counts [[1,1],[1,4]] turn the all-ones matrix into a rank-two matrix. Applying ordinary truncation after that rescaling would predict a positive cost even for identical rank-one reports.

**Worked example.** Observe a full two by two matrix [[2,0],[0,1]], its first row separately as [0,0], its first column as [1,0] and its top left entry as 1. Counts [[4,2],[2,1]] factor. The mean is I, S=2 and Y=diag(2,1). The minimum rank-one cost is 2+1=3, attained by X=diag(1,0). The script independently checks the finite integer candidates and checks the decomposition and candidate lower bound on 256 seeded inputs. Continuous optimality follows from the singular value theorem.

## RATIO-063 · A nonlinear repair estimate from two adjacent measurements

Let λ_1≥…≥λ_d≥0 be squared singular values of Y and let e_j be the elementary symmetric polynomial, equal to S_j(Y) by Cauchy–Binet. Fix 1≤r<d and λ_r>0. Write τ=Σ_{i>r} λ_i, q=e_(r+1)/e_r. Then

    q ≤ τ ≤ (r+1)q,
    0 ≤ τ−q ≤ τ² Σ_{i≤r} 1/λ_i.

If rank is below r, τ=0 directly and no division is needed. The first pair gives a global factor bound. The second gives first-order accuracy in squared repair cost near a rank-r matrix with positive retained spectrum. The factor r+1 cannot be lowered uniformly over unbounded dimensions. Equal positive λ give equality even at fixed d>r.

**Proof.** For each r-subset I write λ_I for its product. Summing λ_I times the total outside I gives (r+1)e_(r+1). Each outside total is at least τ. Conversely every (r+1)-subset contains a tail index, so e_(r+1)≤τ e_r. For the refined bound put P=λ_1…λ_r. The terms extending the top set give e_(r+1)≥Pτ. Under probabilities λ_I/e_r, missing a particular top index i forces a tail index. For fixed i, replace a chosen tail index j in each such I by i. Given the resulting set and j the original set is determined. Summing the original weights therefore costs at most τ/λ_i times e_r. A union bound gives 1−P/e_r≤τΣ_{i≤r}1/λ_i, proving the estimate. This uses classical elementary symmetric polynomial arguments. No claim of a general curvature formula.

## COMPRESS-063 · Order optimization from a sum of products

Given R product terms with real local vectors, T=Σ_a ⊗_i v_i,a, flatten at subset S as U Vᵀ. Its two factor Gram matrices G=UᵀU and H=VᵀV have entries that are products of local inner products on S and its complement. Thus

    rank(flattening) = rank(GH).

Indeed im H=im Vᵀ and ker G=ker U. Both ranks equal the dimension of im Vᵀ modulo its intersection with ker U. The matrices are only R by R and the formula handles dependent terms. Exact arithmetic is assumed.

Group slots with identical ordered lists of local vectors. Each group's count determines its contribution by entrywise powering, and the V62 count recurrence gives an optimal order. This sufficient symmetry test can miss equivalent groups in a different product representation. The count states can still be exponential for distinct lists. The algorithm assumes product terms are supplied and does not infer a small decomposition.

Test two shuffled groups of b binary slots. Each group represents (1,1) to tensor power b plus (1,−1) to tensor power b. Multiplying gives four product terms. A group has rank two on each proper nonempty split by independence on each side and rank one at endpoints. V60 gives optimum 4b−1. For b=4,20,50 the recurrence visits 25,441,2601 states and gets 15,79,199. The b=50 case represents 2^100 array positions without expanding the tensor. This tests an exactly structured family, not a generic speed benchmark.

### Reproduce

Run python3 diagnostics/check63.py alongside the earlier check modules. There are five metric cases, three order tests, 11,476 eligible spectrum and threshold pairs and 257 patch cases, for 11,741 in total. The metric, patch and compressed-input tests are distinct experiments. No end-to-end inference from arbitrary observations is claimed.
