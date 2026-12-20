# Round 62 · Recovering a hidden spectrum and calibrating higher-dimensional checks

Draft for independent review. This round assumes finite real vector spaces. It uses standard orbit dimensions, singular value theory, orthogonal projections, Newton identities and cellular Hodge theory. No novelty or Lean verification claim.

## REVERSE-062 · What a represented symmetry space reveals

Assume a hidden m by n real matrix space, m,n≥3. The input is a basis of the represented linear operator space g consisting of all maps X↦UX+XV in unknown coordinates. In V61 this came from preserving the span of the reconstructed order-three minors. An abstract list of Lie brackets alone is insufficient input. The reconstruction assumes this matrix family. These tests do not identify arbitrary structures from arbitrary symmetries.

**Shape and layout.** The coordinate count N=mn and dim g=m²+n²−1 determine m+n as the positive square root of dim g+1+2N. Recover the unordered dimensions as the two roots with this sum and product. For shuffled scalar coordinates draw an edge between different coordinates when some basis operator has a nonzero entry between them. The span description shows this happens exactly within one row or column. The common closed neighborhood of adjacent vertices is precisely their shared line. Recover all rows and columns, separating the two families by disjointness. Ordering within the two families and interchange of the families are immaterial. General mixing need not preserve this graph.

**Rank without layout.** Given a vector x in the same unknown coordinates as g, compute d=dim span{Ax : A in g}. If X has rank r then

    d = r(m+n−r).

Indeed invertible row and column changes normalize g and can put X into a rectangular identity block of size r padded by zeros. Then UX+XV fills every entry except the bottom right (m−r) by (n−r) block. The expression strictly increases on the possible integer ranks. Arbitrary simultaneous invertible changes of coordinates on x and the represented operators preserve d. This recovers rank even when the displayed coordinates have no recognizable grid.

## SPECTRUM-062 · Nonlinear repair distances without finding a matrix basis

Assume now that the hidden coordinate change is orthogonal, or that its transported inner product is known and used. Let A_i be any Hilbert–Schmidt orthonormal basis of the represented operator space g. Compute the following operator from x and the symmetries.

    K = Σ_i (A_i x)(A_i x)ᵀ + xxᵀ/(mn).

The claim is that K determines every singular value of the hidden X. No search for the underlying layout is needed.

**Proof.** The sum is the evaluation map A↦Ax composed with its adjoint on g. Left and right multiplication spaces intersect in scalar identity maps. Their traceless parts are mutually orthogonal since the Hilbert–Schmidt pairing between left U and right V is tr(U) tr(V). Adding the last term counts the normalized identity direction a second time. We may therefore sum independently over left multiplication by matrix units divided by √n and right multiplication by units divided by √m. Evaluating these rank-one operator sums on a test matrix Y gives

    K(Y) = Y(XᵀX)/n + (XXᵀ)Y/m.

Write λ_i for squared singular values padded to m entries for the left Gram matrix and μ_j for the same values padded to n entries for the right. In singular-vector coordinates K has eigenvalues λ_i/m + μ_j/n, one for each pair. With p_k the sum of k-th powers of the squared singular values, for k≥1

    tr(K^k) = (n/m^k + m/n^k) p_k
              + Σ_{j=1}^{k−1} binomial(k,j) p_j p_{k−j} / (m^j n^{k−j}).

The two endpoint multiplicities differ for rectangular matrices. The nonzero leading coefficient lets us recover p_1 through p_min(m,n) successively. Newton identities determine the multiset, including zeros. The code checks the moments themselves by exact comparison with direct Gram traces. It uses orthogonal basis vectors with inverse squared norm weights to avoid irrational normalization.

**Consequence.** The minimum squared Frobenius correction to rank at most r is the sum of squared singular values after the largest r by the truncated singular value theorem. Thus a nonlinear compatibility problem has an exact repair cost obtainable from represented symmetries and a metric. The target threshold r is additional information. The same left-right transformations preserve multiple rank thresholds. Neither the original matrix nor a choice of its singular vectors is reconstructed.

**Sharp limitation.** Without the metric the spectrum is unidentifiable. Compare the hidden 3 by 3 identity to diag(2,1,1) followed by inverse left scaling diag(1/2,1,1). The observed vector is the identity in both descriptions and conjugation by left scaling preserves the entire operator space. Yet the squared norms are 3 and 6. Taking diag(2,2,1) instead also changes the squared error to rank one from 2 to 5. Rank remains identifiable. No numerical conditioning guarantee for noisy moments is asserted.

## SIMPLEX-062 · Higher-dimensional local-to-global calibration

Consider a finite simplicial complex with measurements on oriented k-faces, k≥1. Let B be the boundary from k-faces to (k−1)-faces, and C have as rows the signed boundaries of all (k+1)-faces. Thus BCᵀ=0. Use the standard Euclidean metric on face entries. Let Z=ker B and let P project onto Z. The cost of the smallest correction to a coboundary Bᵀu is R(x)=‖Px‖². Put h=dim Z−rank C, the real Betti number in degree k.

**General linear formula.** With y=Cx and H=Z intersect ker C,

    R(x) = yᵀ(CCᵀ)^+ y + ‖projection_H x‖².

Indeed the two summands project onto orthogonal complements inside Z. This holds for any finite real chain complex with these inner products. From signed readings y exactly h more independent, suitably chosen scalar linear measurements suffice to recover R for every x. Measure an orthonormal basis of H. Fewer deterministic adaptive measurements fail along the zero transcript by dimension. No such conclusion follows just from knowing one scalar energy.

**Proposed classification for strictly positive local weights.** Group the (k+1)-faces by connectivity through shared k-faces. For a group on s vertices call it complete if it contains every (k+2)-subset of those vertices as a face. No assumption on the presence of higher-dimensional simplices is needed. There are weights w_f>0 with

    Σ_f w_f (Cx)_f² = R(x) for all x

exactly when h=0 and every group is complete. Then each face in a group on s vertices has weight 1/s, uniquely. An empty set of checks is allowed when Z=0.

**Necessity.** Let L=Cᵀ diag(w) C. Equality gives L=P, so h=0 and L²=L. Fix a set T of k vertices. Consider the graph with vertices a for which Ta is a k-face, with edge ab if Tab is a (k+1)-face. Here concatenation denotes union. Orient the faces Ta so their induced signs on T agree. Distinct Ta,Tb have negative L entry if adjacent and zero otherwise.

If a and b are nonadjacent but share a neighbor c, the entry of L² between Ta,Tb is positive. Each intermediate Td contributes a nonnegative product, positive for d=c, and the endpoints contribute zero. Any other possible intermediate k-face must contain a,b and all but one vertex of T to share k vertices with both. This would require the absent face Tab. Thus idempotence fails. Each such graph is therefore a union of cliques.

Consequently any two (k+1)-faces sharing a k-face force every (k+2)-subset of their union. For each vertex removed from their common part use the graph above with T the remaining k common vertices. To propagate this, start with one face and grow a connected group. If a new face adds vertex v to a complete group on U, then v occurs with some (k+1)-subset S of U. For any b in U outside S, the faces Sv and Sb force v with every one-element replacement of S by b. All (k+1)-subsets of U are connected by replacements. This preserves completeness at every step.

**Sufficiency.** The groups occupy disjoint sets of k-faces. On a complete group the full simplex boundary operators satisfy CᵀC + BᵀB = s I using the group's local lower boundary. Diagonals add to s and adjacent off-diagonals cancel by opposite boundary signs. Hence CᵀC acts by s on its row space and by zero on the orthogonal complement. Weight 1/s projects onto each such row space. Since h=0 the sum projects onto Z. Two distinct facets of any one check occur together only there, so their off-diagonal entry fixes its weight.

**Example.** Use triangles as measurements and tetrahedra as checks. A hollow tetrahedron has one invisible dimension. Filling it makes the unique weight 1/4. Two filled tetrahedra glued along a triangle detect every obstruction but do not admit positive diagonal calibration. Completing all five tetrahedra on those five vertices gives weight 1/5. These are different statements about detection and exact metric recovery.

## ORBIT-062 · Reducing the order search

If swapping two slots preserves a tensor up to sign, it preserves every flattening rank after relabelling. The code uses V59's negative swaps only. In each resulting group of slots all permutations act up to sign. Thus r(S) depends only on the counts t_i of chosen slots in the respective groups. For group sizes b_i the subset recurrence of V61 descends to

    D(t) = r(t) + min_{i with t_i>0} D(t−e_i),    D(0)=1.

Each increment is realizable by taking an unused slot in that group. The number of states drops from 2^N to Π_i(b_i+1). This is polynomial for a fixed number of groups and remains exponential with many singleton groups. The reduction concerns the order search alone. Computing the ranks can still be expensive. This uses discrete slot symmetries and does not automatically turn every continuous coordinate symmetry into a slot permutation. Independent factorization in V61 may yield further reductions.

### Reproduce

Run python3 diagnostics/check62.py next to check59.py and check61.py. Three layouts, 26 orthogonally mixed moment and rank comparisons, 13 additional nonorthogonal rank comparisons, 1,450 degree-two complexes, 64 degree-three complexes and four order optimizations give 1,560 cases. The orthogonal change is a rational reflection mixing every coordinate, after shuffling. The other test adds unequal diagonal scaling. Degree two enumerates all triangle subsets on five labelled vertices and all allowed fillings with complete lower skeleton. Degree three uses all tetrahedra on six vertices with all choices of 4-simplex fillings. Exact linear equations independently solve for positive weights on a cycle basis. The count of exact cases includes zero cycle spaces. Finite checks are separate from general proof.
