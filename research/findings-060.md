# Round 60 · What changes when we preserve only equality?

Research draft for independent review. The computations use exact integers and fractions. No novelty or Lean verification claim. Gaussian elimination, graph potential fitting and polarization are established tools.

## MOVES-060 · Recovering a dimension without the determinant recognizer

The input is the expanded V58 discrepancy polynomial in randomly renamed scalar variables. The discovery routine sees no matrix layout, determinant test, examples labelled by rank or target threshold. It uses V59's square extraction, without calling V59's matrix interpretation. The researcher supplies sign reversals, matched additions, a sparsification algorithm and a threshold hypothesis. These choices were informed by the earlier solution.

First search increasing support sizes for simultaneous sign flips preserving the polynomial. Every nonzero monomial must contain an even number of occurrences from the support. Skip supersets of previous hits and stop after the supports distinguish each ordered pair in the sense that some support contains the first and misses the second. These are heuristics. For the three tested grids, the supports recovered are the individual rows and columns. Indeed determinant square cross terms for a transposition force even intersection with every rectangle, since every rectangle extends to a 3 by 3 minor. Such a binary mask is the XOR of row and column selections, by comparing every entry with the first row and column. The smallest genuinely mixed masks have size at least m+n−2, larger than either side for m,n≥3. Every whole row or column works. In these grids the stopping criterion first holds after both types have appeared.

For each ordered disjoint pair of equal-sized supports and each bijection, consider adding t times the source entries into the matched target entries. Write D for the directional derivative Σ x_source ∂_target. The substitution on polynomials is exp(tD), a finite sum at each degree by disjointness. Compare two tests.

* Exact value preservation requires DP=0.
* Let W be the span of the recovered square roots. The sufficient condition DW⊆W preserves their common zero set since the substitution and its inverse preserve W. For real sums of squares this is precisely the zero set of P. The implementation uses disjoint monomial supports of this particular basis for linear reduction. No necessity is asserted.

| Shape hidden from search | Sign supports | Exact additions | Span-preserving additions | Inputs checked |
|---|---:|---:|---:|---:|
|3 by 3|6|12|12|19,683|
|3 by 4|7|6|18|140|
|4 by 4|8|0|24|140|

Ordinary row and column additions preserve the span by multilinearity of minors. Their counts m(m−1)+n(n−1) exhaust the accepted moves in these three searches. The change in the strict test has a direct explanation. In the 4 by 4 case a shear can change the sum of squared volumes of triples. On a diagonal matrix with diagonal (1,1,1,0), adding the first row to the fourth doubles the discrepancy from one to two, keeping it positive.

**Compression.** An initial graph on the ternary 3 by 3 grid used discovered sign flips and additions with t=±1 that remain in the grid. It produced 22 connected components. Restricting intermediate values limits reachability, and the exact discrepancy is itself invariant here. In the revised search, scan coordinates in their shuffled order. At a nonzero pivot use every discovered move with that pivot as a source to clear the corresponding target by the exact ratio. Record the final count of nonzero coordinates. No test of a determinant or a matrix dimension enters compression.

For the recovered moves this is ordinary elimination in a hidden grid. Clearing a pivot column by row additions leaves the pivot row unchanged, and clearing its row by column additions leaves the pivot column unchanged. Interleaving these operations therefore works. Earlier isolated pivots stay isolated. A subtlety is that a zero scanned before the next pivot can become nonzero during elimination. To guarantee completion, restart the scan of unprotected coordinates after each pivot. At termination the remaining nonzeros lie in distinct rows and columns. Their count equals rank since the moves are invertible, and no matrix with fewer nonzero entries can have this rank.

The fitted threshold is the largest compressed count on a zero example. All tested cases separate at two. For 3 by 3, the counts of examples at compressed sizes 0,1,2,3 are 1,338,7536,11808 respectively. The other shapes use 100 seeded dense draws and 40 seeded low-width product draws each. The proof of the threshold on these grids combines the identified moves with the classical rank criterion from V58. This is reconstruction inside a designed search space. It does not show unconstrained invention of rank. The high cost of expanding polynomials and testing masks remains.

## CYCLE-060 · Transfer to inconsistent pairwise measurements

Use a complete graph on n≥3 vertices. A measurement x_ij points from i to j, with x_ji=−x_ij. Ideally x_ij=u_i−u_j for some scores u. Measure discrepancy by

    Q(x) = Σ_{i<j<k} (x_ij + x_jk − x_ik)².

The new search enumerates signed translations supported on increasingly many edges, with coefficients ±1 up to an overall sign. Because Q is a sum of squares of linear forms, Q(v)=0 is equivalent to Q(x+v)=Q(x) for all x. For n=3 through 6 it finds n shortest translations up to sign, each on n−1 edges. This is a separate search using the same symmetry principle, with a different supplied move family.

**Classification.** Zero triangle sums give x_ij=x_i0−x_j0 by triangles through vertex zero. A nonconstant potential with an extreme level of size a has at least a(n−a)≥n−1 unequal pairs. Equality requires exactly two levels with one singleton. Thus the shortest translations are signed vertex stars. They span the potential space. Setting all edges at vertex zero to zero by such translations leaves exactly the discrepancies of the triangles through zero as coordinates.

**Approximation.** Put u_i=Σ_j x_ij/n, taking x_ii=0, and r_ij=x_ij−u_i+u_j. The row sums of r vanish, so it is orthogonal to all potential differences in the ordinary edge inner product. Expanding Q gives n Σ_{i<j} x_ij² − Σ_i(Σ_j x_ij)², by collecting the cross terms meeting at each vertex. Since Q is unchanged by subtracting potentials,

    min_v Σ_{i<j} (x_ij−v_i+v_j)² = ‖r‖² = Q(x)/n.

On a complete equally weighted graph, the discrepancy gives the exact squared error in fitting consistent scores. Missing edges can spoil the conclusion. A chordless four-cycle can have nonzero circulation and no triangles.

## PROBE-060 · How much orientation information is missing?

Suppose only Q(x) and queries Q(x+a) for known additive shifts a are available. Q(x)=Q(−x), so the baseline misses orientation. By polarization

    [Q(x+e_ij)−Q(x)−(n−2)]/(2n) = r_ij

for the oriented coordinate unit vector e_ij with i<j, since its edge belongs to n−2 triangles. Query only edges away from vertex zero. Recover all remaining residual entries from zero row sums. This uses exactly d=(n−1)(n−2)/2 extra queries. It recovers the whole residual. The original potentials remain invisible to every such query.

**Worst-case optimality.** The residual space has dimension d because potential differences have dimension n−1. Fix a positive baseline corresponding to unit residual norm. Along a deterministic adaptive branch answer each shifted query by that baseline plus Q(a). After fewer than d shifts there exists a unit residual orthogonal to all the selected shifts. It and its negative both give that entire transcript, so unique recovery fails. This lower bound concerns exact worst-case reconstruction by translated scalar queries with a known baseline. The known zero baseline needs no extra queries.

Example for three items with x_01=2, x_12=3, x_02=4. The triangle discrepancy is +1. Negating the measurements reverses it. Both baselines are one, but adding one to edge 12 gives energies four and zero. One extra number resolves the sign.

## ORDER-060 · Optimizing the order of independent factors

For nonzero tensors on disjoint slot groups, take their tensor product. Allow arbitrary slot order with a recorded inverse permutation so the multilinear evaluation remains unchanged. This freedom need not be available in a chronological experiment. At each cut, the rank equals the product of the local ranks at the corresponding prefixes by the Kronecker product rule.

Let L_g be the minimum sum of consecutive ranks of factor g, endpoints included, over allowed internal orders. With unrestricted interleaving and internal choices independent, the minimum global sum is

    1 + Σ_g (L_g−1).

Charge each noninitial cut to the factor that just advanced one slot. Every other rank is at least one, so this cut costs at least that local rank. Sum and add the initial one. Processing factors one at a time in their optimal internal orders attains equality. This gives a direct optimizer once the independent factors and their internal orders are available. It does not infer general factorization. The same charging proof yields a peak optimum equal to the maximum of the independently optimized local peaks.

For determinant factors of orders m_g, L_g=2^m_g by the binomial profile. Any grouped order is optimal. A strict increase occurs whenever a different factor advances while a nonsingleton determinant remains partly processed. The diagnostic enumerates group schedules, ignoring internal names, and compares their minima with the formula.

### Reproduce

Run python3 diagnostics/check60.py next to check59.py. The standard library checks 19,963 compression inputs, 956 graph residuals and 8,050 schedules. The case count excludes preliminary symmetry checks. Tests support the draft and do not establish priority or formal verification.
