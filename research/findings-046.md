# Round 46 · Ranks at the first discrepancy

Draft for independent review. The underlying tools are finite linear representations, Hankel matrices, tensor flattenings and symplectic linear algebra. No claim of novelty or Lean verification. All ranks are over the reals.

## CUT-046 · A joint bound across all cuts

Let f(w)=α M_w β be a scalar function on words with a D-dimensional linear representation. Suppose it vanishes on all words shorter than n but not on all words of length n. Let F_j be the matrix of f(uv) with |u|=j, |v|=n−j and r_j its rank. These are all the ways of arranging the same first nonzero tensor as a matrix, including its vector endpoints.

    Σ_{j=0}^n r_j ≤ D.

Indeed concatenate rows indexed by prefixes of lengths 0 to n and columns indexed by suffixes of lengths n down to 0. The entry is f(uv). This matrix factors through D coordinates via α M_u and M_v β. It is block lower triangular since the shorter coefficients vanish. Select a nonsingular r_j-square minor in each diagonal block. Together they give a triangular block minor whose determinant is their nonzero product.

For two competing models of dimensions d₁,d₂, block diagonal concatenation represents their difference with D=d₁+d₂. For comparison with a letter permutation use permuted matrices. For reversal additionally transpose matrices and exchange transposed endpoints. Thus D=2d suffices for all of these comparisons to a transformed d-dimensional model. Arbitrary permutations of positions need their own dimension bound. No claim for unrestricted transformations.

If the comparison is reversal followed by an involution τ on letters, r_j=r_{n−j} by transposition and reindexing. At even n the central matrix is alternating after indexing columns by transformed reversed words, hence its nonzero rank is even. For ordinary reversal at odd n=2m+1, the ranks at m,m+1 must both be at least two. Otherwise rank-one cuts on either side give A ⊗ b ⊗ C. Reversal antisymmetry forces C proportional to reverse(A) by uniqueness of the outer factors. Such a tensor is symmetric, a contradiction. At n=1 ordinary reversal is trivial. Consequently even n≤2d−2 and odd n≤2d−3. For nontrivial τ a middle letter factor can change sign. A one-state biased coin compared with its reversed complement already differs at length one. Thus the ordinary bound need not persist under that change.

## CORE-046 · What remains close to the latest possible signal?

For ordinary reversal and n=2d−2−s, subtract one for each of the n+1 nonzero cuts.

    Σ (r_j−1) ≤ s+1.

The following lists omit the surrounding ranks of one. Assume enough positions for the displayed pattern.

| Steps early s | Central ranks above one | Description |
|---|---|---|
| 0 | 2 | Two central letters |
| 1 | 2,2 | Three central letters |
| 2 | 4 or 2, with an optional mirrored pair of twos when the center is 2 | The pair may be separated from the center |

For s=0 and 1 the forced central ranks exhaust the allowance. For s=2 there can be one extra mirrored pair of rank two when the center has rank two. The pair can be adjacent to the center or farther away. The latter possibility matters because extra structure can occur out near the ends of the recording.

More precisely at s=0 or 1 every outer cut has rank one. Splitting successively there gives a product of individual letter factors on the left, its mirror on the right, and an antisymmetric middle C of length two or three. For odd n write the three-letter array as C(i,b,j). Each slice in i,j is alternating. Their combined column span has dimension two by the first internal rank. In a common two-dimensional space alternating matrices form a line. Therefore all slices are multiples of one matrix and

    C(i,b,j) = h(b) [a(i)c(j) − c(i)a(j)].

At maximal delay the same expression holds without b and h. This is a restriction on the signed probability difference. Individual word probabilities can be much more complicated. No assertion about finite sample identifiability follows.

### Positive examples

Use the orthogonal columns s_0=1 and s_j with j leading ones then −j and zeros, indices from zero. For k outputs assign basis edge i→j a contrast q_l=e_l−e_{k−1}, 0≤l<k−1. For a list of E edges use symbol matrices

    M_b = [B 11ᵀ + Σ_edges q_l(b) s_i s_jᵀ] / (B k d),    B=1+Ed².

All entries are strictly positive. Their sum is 11ᵀ/d, so hidden states are iid uniform in stationarity. Index paths below are in an orthogonal basis, distinct from physical states. Only paths starting and ending at index zero contribute by orthogonality. Every allowed step has a fixed nonzero norm factor independent of the letter.

Take a bidirectional chain from 0 to h with contrast q_0 on both directions. At h attach a directed cycle of length c=2,3 or 4 using c−1 new indices, with q_0 along the first c−1 edges and q_1 on the return (k=3). Then d=h+c. Paths avoiding the cycle give reversible contributions by transposing the symmetric chain matrices. The shortest path using the cycle goes out, around once and back, of length 2h+c. Its probability difference is a nonzero constant times the outer q_0 factors and the cycle product minus its reversal. At every internal cycle cut the two left factors and two right factors are each independent, hence rank two. This realizes s=0,1,2 respectively. For rank four replace the cycle with two leaves whose outward and return contrasts are q_0,q_1 and q_2,q_3 (k=5). The two alternating pairs on independent directions give rank four at length 2h+2 with d=h+3.

For a separated pair, use the two-edge cycle with h≥2. Duplicate an internal chain vertex j (1≤j<h) by adding a second route j−1 to a new vertex to j+1, with contrast q_1 on both steps in both directions. Now d=h+3. The shortest outward chain tensor is a product except on positions j and j+1, where it has a factor proportional to q_0 ⊗ q_0 + c q_1 ⊗ q_1 for a positive norm ratio c. The return is its mirror. The independent choices of shortest outward and return routes give rank two exactly at cuts j, h+1 and 2h+2−j, with all other ranks one. A center of two alone is possible by padding a smaller representation, since the assumed dimension need not be minimal.

## FORM-046 · Symplectic explanation of the bound

For ordinary reversal write p(w)=α M_w β and f=p−p∘rev. Set z_u=(M_uᵀ αᵀ, M_{rev(u)}β). Pair via the nondegenerate alternating form

    B((x,y),(s,t))=xᵀt−yᵀs.

Then B(z_u,z_v)=f(u rev(v)). Let V_j be the span through length j, V_{−1}=0. We have V_i perpendicular to V_j whenever i+j<n. This gives an induced pairing

    (V_j/V_{j−1}) × (V_{n−j}/V_{n−j−1}) → R

of rank exactly r_j, because the exact-length word lists span the two quotient spaces. Thus each cut consumes at least r_j new dimensions. If the sum equals 2d, every quotient has exactly that dimension, V_n fills the space, and each induced pairing is nondegenerate. In particular V_j perpendicular complement equals V_{n−1−j} by dimension and inclusion.

When n=2d−3 the sum is forced to equal 2d. V_{d−2} then has dimension d and equals its perpendicular complement, a Lagrangian subspace. The two middle quotients of dimension two pair perfectly with each other. At n=2d−2 instead the middle two-dimensional quotient pairs with itself by a nondegenerate alternating form. This is linear symplectic geometry. There is no assumption of a Hamiltonian physical system. Appending letters is self-adjoint for B and need not preserve B.

## STABLE-046 · A quantitative but absolute guarantee

Let f be the difference of two probability laws at each length, represented jointly in dimension D. Fix n≥1 and suppose for every k<n the Euclidean norm of the length-k difference vector is at most ε, with 0<ε≤2. For all longer lengths the same norm is at most 2. Take t=(ε/2)^(1/(n+1)). Across all F_j at length n, the sum of squares of the singular values remaining after keeping the largest D collectively is at most

    4 n(n+1) t².

Indeed multiply row block i of the previous concatenated matrix by t^i and column block j (suffix length n−j) by t^(−j). This preserves rank and leaves diagonal blocks unchanged. Each shorter block has Frobenius norm at most ε t^(−n)=2t. Each longer block has norm at most 2t. There are n(n+1) off-diagonal blocks. Apply the best rank-D approximation theorem in Frobenius norm to the block diagonal matrix, whose singular values are precisely the pooled lists. The case ε=0 follows directly by triangularity.

For example, if the length-n vector has norm S>0, the relative pooled error is at most 2√n t/S since the pooled norm is √(n+1) S. This bound can be weak. A small tail across cuts does not by itself guarantee one tensor satisfying all desired ranks simultaneously.

### Why relative rigidity needs an additional hypothesis

Use the two-leaf example at h=0, d=3, k=5. Multiply all contrast terms by λ in (0,1]. For n=4 the maximal-delay prediction would be central rank two under exact earlier equality. Here the two-letter discrepancy is λ² times a fixed rank-four matrix. All earlier discrepancies tend to zero. At length four, excursions away from zero require at least two contrast terms, so the entire discrepancy is O(λ²). Summing over the first and fourth symbols gives the two-letter discrepancy by stationarity. This marginal is left and right multiplication of the central flattening by fixed matrices of operator norm √5. Its fourth singular value is therefore at most five times the fourth singular value of the central flattening. Thus the fourth singular value of that flattening is bounded below by a positive constant times λ². Even after normalization it stays away from zero. Earlier absolute errors alone cannot guarantee a relatively rank-two central signal. This example has genuinely earlier discrepancies, as permitted by the approximate question.

### Reproduce

Run python3 diagnostics/check46.py with the standard library. The 18 targeted cases include 14 positive constructions, three small-signal settings and a reversed-complement example. Integer path weights and rational elimination check first nonzero ranks. The small-signal checks verify the marginal identity and rank obstruction. They do not prove the uniform singular-value estimate. No new performance benchmark this round.
