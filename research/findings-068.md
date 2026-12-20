# Round 68 · Learning overlap, ambiguous commutators and scaling balanced recovery

Draft for independent review. Exact real inner products and noiseless queries unless otherwise specified. No priority claim or Lean verification. The program and proof address a structured family.

## SCALE-068 · 1,000 slots with at most 995 queries

Use V64's two equal hidden blocks. A query on an even subset returns the parity of the labels after decoding the two possible entry values. Set slot 999 to zero by complementing if necessary. It supplies a parity correction to allow any subset of the other bits. The binary counting bound is ceil(log₂(binomial(1000,500)/2))=994.

**The prefix.** Keep k=18 labels free, N=2^k. For each assignment u store the current number w(u) of ones among the free and processed bits. When r bits remain unprocessed, a query of the next bit XOR q·u has child count imbalance equal in magnitude to the Walsh coefficient at q of

    f(u)=binomial(r−1,500−w(u))−binomial(r−1,499−w(u)).

Out-of-range coefficients are zero. This follows by counting completions of the remaining r−1 bits for each value of the next bit. The answer fixes that bit as an affine function of u, so update w and store the mask and answer for reconstruction.

**Linear work in the table size.** In V67 the prefix computed every coefficient. Here choose the high mask bit, then the next, by conditional mean squares. Split a table into halves a,b. The two choices leave tables a+b and a−b. Orthogonality identifies the mean square of their remaining Walsh coefficients with the squared Euclidean norm of each table. The average of the two norms squared is the original norm squared. Choose the smaller using the sign of a·b. Iteration costs O(N) scalar operations and the final absolute coefficient is at most the initial Euclidean norm.

**Exact rounding budget.** Let B be the largest absolute adjacent difference of the binomial row, including zero endpoints. Round S f/B to nearest integers for S=2^20. The selected rounded coefficient is at most √N S. Thus the original imbalance is at most √N B + NB/(2S). For convenience the implementation and independent cap check allow NB/S. Intermediate table entries are at most NS and every dot product fits signed 64 bits since even the loose bound N²S²=2^76 is avoidable: the squared table norm never increases from NS²=2^58, so the sum of absolute products across the two halves is at most 2^57. The binomial preprocessing itself uses arbitrary precision integers.

For r from 981 down to 2 inclusive, update the initial partition count M by

    M ← floor((M+floor(√(N B²))+ceil(N B/S))/2).

The cap is 16,388 after 980 queries. Each retained assignment has weight 499 or 500 and forces the final bit. The V66 nonzero-mask bound applied from dimension 18 down to 7 leaves at most eight points in dimension six after another 12 queries. Eight points in dimension six admit a bisection. Otherwise, among masks on a hyperplane through zero giving even intersection counts, the 31 nonzero ones have absolute imbalance at least four. The other 32 have at least two. This requires squared energy at least 64+31·16+32·4=688, exceeding 64·8=512. Pad smaller sets if needed. Four and two points split by the nonzero-mask bound. The suffix uses full Walsh transforms and deletes one pivot per answer as in V67. Total 980+12+3=995. Whether 994 always suffice here remains open.

**Asymptotic consequence.** For sufficiently large even n, choose k=ceil(3 log₂ n), N=2^k and S=N. Take n−2−k prefix queries. Each B_r≤2^(r−1), so after halving at each step and propagating subsequent halvings each rounding-adjusted imbalance contribution is at most √N+1 at the end. The final cap is O(N/√n + n√N)=O(N/√n) by the central binomial estimate. For the suffix, a set of size m can be reduced to at most (m+√m)/2 per query. Taking square roots gives √m_next ≤ (√m+1/2)/√2. After ceil(log₂ m) steps at most four candidates remain, requiring at most two further questions. If dimensions run out sooner the set has already been identified. Thus the total is n−(log₂ n)/2+O(1), within an additive constant of counting, with polynomial time and storage. This uses growing integer widths, including O(n)-bit binomials. The supplied executable uses the smaller fixed parameters for n=1,000. This argument does not guarantee exact query optimality or practical memory for every n.

## FEATURE-068 · Finding the overlap correction without a supplied overlap variable

Use V67's fit direction u, hidden direction h and data x. Let A be the actual drop in squared residual after hiding h and refitting u, and B the naive loss computed by projecting the original residual on h. For independent u,h the program computes A and B directly from successive projections. It supplies no squared cosine feature. It generates every pairwise inner product among x,u,h and all products up to degree two of those six scalars, including the constant. Multiply each of the 28 expressions by A and B in turn. Search all signed sums of one to three distinct features up to global sign.

On twelve seeded four-dimensional training cases the only shortest relation was

    A ⟨u,u⟩ ⟨h,h⟩ − A ⟨u,h⟩² − B ⟨u,u⟩ ⟨h,h⟩ = 0.

Five hundred fresh tests in dimensions 2,3,5,8,12 agreed. Rearrangement recovers V67's result A=B/(1−t) with t the squared cosine. The analytical justification remains orthogonal residualization as in V67. The training search was designed after seeing the identity. Dot products, the two observed losses, degree and sparsity limits and unit signs are supplied. This is a more restricted claim than autonomous concept invention.

## BRANCH-068 · What the commutator measures

Let P project orthogonally onto the adjustable space U, R onto the hidden space H, Q=I−P, and T project onto QH. For r=Qx, V67 gives true loss ⟨r,Tr⟩ and naive loss ⟨r,Br⟩ with B=QRQ. Define E=T−B. The range of B is QH because B=(QR)(QR)ᵀ. Consequently TB=BT=B and E is positive semidefinite. For C=PR−RP,

    E−E² = B−B² = Q R P R Q = Q Cᵀ C Q.

For unit r in U-perp and e=⟨r,Er⟩, this implies

    e(1−e) = ‖Cr‖² + ‖Er−er‖².

This second term is the spectral variance of E on r. Along an eigenvector, the commutator determines e only up to the two roots (1±√(1−4‖Cr‖²))/2. More generally the operator K=QCᵀCQ determines E uniquely if all eigenvalues of E are known to be at most 1/2, via E=(I−√(I−4K))/2. Without such information K can lose the branch.

**Exact counterexample.** Fix U the horizontal axis, r=(0,1), and take H spanned by (1,3) or (3,1). Both yield the identical full commutator [[0,3/10],[−3/10,0]]. True loss is one in both. The naive loss is 9/10 or 1/10 respectively. Their errors are 1/10 and 9/10. Replacing 3 by a growing integer makes one error approach one even as the commutator norm tends to zero. At exact coincidence QH collapses and the error vanishes. Hence a small commutator alone cannot certify small loss error.

## NETWORK-068 · Where the cycle formula breaks

Consider shears I+u_i v_iᵀ with nonzero vectors and v_iᵀu_i=0. For a common metric G the shear amplitude is δ_i=√((u_iᵀG u_i)(v_iᵀG^(-1)v_i)). As in V67 the length multiplier in either direction is (√(4+δ_i²)+δ_i)/2. No condition budget here. Define W_ij=|v_iᵀu_j| and let δ_* be the infimum of max δ_i. Then

    maximum cycle geometric mean of W ≤ δ_* ≤ √ρ(W entrywise squared).

For the lower bound multiply Cauchy–Schwarz inequalities around a cycle. For the upper bound put M_ij=W_ij². For λ>ρ(M) take z=(λI−M)^(-1)1, positive by the Neumann series. Set G^(-1)=Σ_j z_j u_j u_jᵀ + εI. Then u_iᵀG u_i≤1/z_i by conjugating the single-summand inequality with G^(1/2), and v_iᵀG^(-1)v_i=(Mz)_i+ε‖v_i‖². Let ε decrease to zero then λ decrease to ρ(M). In particular arbitrarily small distortion above one is possible exactly when the positive interaction graph is acyclic. The lower bound is zero for no cycles.

**A gap even in the plane.** Use directions u_1=(1,0), u_2=(3/5,4/5), u_3=(3/5,−4/5), with v_i their quarter turns. The largest W entry is 24/25 and occurs in both directions, so the cycle lower bound is 24/25. Normalize det G=1. In two dimensions δ_i=u_iᵀG u_i. The rank-one projectors u_i u_iᵀ with weights 7/16,25/32,25/32 sum to I. Thus max δ_i≥tr(G)/2≥1. The identity attains one. The cycle formula for coordinate shears cannot be transferred unchanged to these general shear directions. The diagnostic checks the weighted trace identity on rational inputs. The general upper bound is a proof draft.

### Reproduce

Run python3 diagnostics/check68.py with the standard library. Run python3 diagnostics/recovery68.py separately with NumPy 2 or later. Five seeded or structured 1,000-slot runs check exact identification up to complement and enforce the query cap. Timings exclude preprocessing. The 1,405 Python diagnostic cases comprise one arithmetic certificate, one feature search, 500 transfers, 400 two-branch comparisons and 503 planar metric tests. The diagnostics are distinct from the proofs.
