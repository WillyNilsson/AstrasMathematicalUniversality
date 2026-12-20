# Round 61 · When do local measurements determine repair cost?

Draft for independent review. This uses finite real vector spaces, simple unweighted undirected graphs and Euclidean edge distance. Orthogonal Hodge decomposition, projection by pseudoinverse, linear symmetry methods and tensor flattening are standard tools. No priority claim or Lean verification.

## METRIC-061 · A classification for triangle discrepancies

Give every edge one orientation and record a signed real measurement x_e. Let B be the vertex by edge incidence matrix and let C contain the signed boundary row of each triangle, with arbitrary consistent traversal of that triangle. Write Z=ker B for the cycle space and P for its orthogonal projector. The squared cost of the smallest correction to potential differences is

    R(x) = min_u ‖x−Bᵀu‖² = ‖Px‖².

Ask whether the sum Q of squared triangle discrepancies, ‖Cx‖², equals c R for a single c>0 and every x. Allow disconnected graphs. Ignore isolated vertices. A block graph here means a graph whose maximal cliques, including bridges as two-vertex cliques, have a forest as their vertex-clique incidence graph. Equivalently every biconnected block is a clique.

**Proposed classification.** Q=cR exactly on block graphs whose maximal cliques of size at least three all have the same size c. For forests every c works. More generally, there exist strictly positive triangle weights w with Σ w_T (Cx)_T²=R(x) for all x exactly on block graphs. Each triangle in a maximal clique of size s then has weight 1/s, uniquely.

**Necessity.** Normalize to R and put L=Cᵀ diag(w) C. Equality of quadratic forms gives L=P, hence L²=L. Suppose two triangles share edge uv and their other vertices a,b are nonadjacent. Orient all edges incident to u outward, which just changes coordinate signs. For e=ua and f=ub, L_ef=0. In (L²)_ef an intermediate edge must belong to a triangle with e and one with f. Apart from e,f whose terms vanish, it must be ux or ab, and ab is absent. Each ux contributes a product of two negative off-diagonal entries when both triangles exist, zero otherwise. The term x=v is positive. Contradiction.

Thus the common neighbors of every edge form a clique. Each edge belongs to a unique maximal clique, obtained by adjoining all its common neighbors. Triangle boundaries lie in separate edge groups. Since L=P the triangle boundaries span Z. Every simple cycle must lie wholly in one group. Indeed restriction to each group must be a circulation, whereas a nonempty proper subset of the edges of a simple cycle with their original signs cannot balance. A cycle in the vertex-clique incidence graph would give a simple cycle using edges from different cliques by joining the successive distinct vertices inside each successive clique. Two cliques cannot share two vertices. Hence that incidence graph is a forest.

**Sufficiency and weights.** In an incidence forest a simple cycle cannot cross cliques. Compress each maximal run of edges in one clique to a single step through that clique node. A crossing cycle would yield a closed walk without immediate backtracking in a forest. Thus Z is an orthogonal direct sum of the clique cycle spaces, using the elementary fact that simple cycles span Z. Within a clique of size s, CᵀC = s I − BᵀB on its edges by comparing diagonal and off-diagonal entries. The left side kills potential differences and acts by s on cycles. Weighting by 1/s yields the projector. A pair of adjacent edges within a triangle identifies its unique weight through their off-diagonal entry. For Q=cR all these weights are 1/c. This proves both assertions.

**Small diagnostic.** Two triangles sharing an edge give independent boundary rows with Gram matrix [[3,1],[1,3]] after choosing signs. The energies per unit repair cost are 2 and 4 along the difference and sum of the rows. No scalar calibration works. Even positive reweighting cannot achieve exactness. In contrast a triangle and a four-vertex clique sharing one vertex admit weights 1/3 and 1/4. The code tests the unweighted classification by independent rational action on a cycle basis for all labelled graphs on three through five vertices. It also solves the weighted equations on the same cycle bases, independently testing positivity against the incidence forest criterion.

## HOLES-061 · Measuring what triangles miss

The undetected residual space H=ker B intersect ker C has dimension

    h = |E|−|V|+number of connected components−rank C.

It is the harmonic representative space for first real cohomology after filling all triangles. Triangle sums see no element of H. Even arbitrarily many translated measurements Q(x+a) cannot separate x from x+z with z in H. When h=0 and cycles exist, the least and greatest eigenvalues of CᵀC restricted to Z are the sharp constants bounding Q/R for R>0. If h>0 there is no positive lower bound.

**Example with every edge monitored.** Start with a four-cycle. For each of its four sides add one new vertex joined to both endpoints. There are eight vertices, twelve edges, five independent cycles and four independent triangle rows. Put +1 along the directed square and +1/2 on each edge of the corresponding two-step detour in the same direction. All triangle sums vanish while the square sums to four. This assignment balances at every vertex, so R=4+8/4=6. Scaling makes the hidden cost arbitrarily large.

**Exact repair with extra measurements.** Given the full signed triangle vector, exactly h additional signed linear observations are necessary and sufficient for exact R on all x. Extend the triangle row span to Z by selecting h fundamental cycles from a spanning forest, greedily retaining rank increases. Stack the rows into M and put y=Mx. Then

    R = yᵀ(MMᵀ)^+ y,

where + denotes the Moore–Penrose pseudoinverse. Indeed Mᵀ(MMᵀ)^+M is the row-space projector by singular value decomposition. On the all-zero transcript fewer than h deterministic adaptive linear queries leave a nonzero direction in H, indistinguishable from zero. This argument assumes signed triangle readings at the start. A scalar Q alone may already lose essential information even when h=0. The formula permits cross terms between readings, unlike diagonal reweighting in METRIC-061.

## FLOW-061 · Discovering linear transformations by equations

Use the expanded V58 real polynomial S, the sum of squares of all order-three minors. Supply only shuffled polynomial coordinates to the solver. For N variables consider a general N by N unknown matrix A and the derivative D_A f(x)=∇f(x)·Ax. Solve two homogeneous linear systems by exact rational elimination.

1. Equate every coefficient of D_A S to zero. Then exp(tA) preserves S for all real t and conversely.
2. Recover a vector f of square roots via V59. Introduce a fully unknown coefficient matrix K and impose D_A f=Kf. Then f(exp(tA)x)=exp(tK)f(x) by the linear differential equation. This preserves the common zero set. The recovered roots here have disjoint supports so K is uniquely determined by A.

Unlike V60's candidate matching search, this uses all linear infinitesimal directions. It assumes linear flows and a polynomial representation. It does not enumerate discrete symmetries or arbitrary nonlinear operations.

| Shuffled shape | Dimension preserving S | Dimension preserving the root span |
|---|---:|---:|
|3 by 3|16|17|
|3 by 4|14|24|
|4 by 4|12|31|

These count independent continuous directions, not individual operations. The exact counts in column two are computational. The third column has a general explanation.

**Argument for the span and zero-set dimensions.** For m,n≥3 all maps X↦UX+XV occur, since exp(tU)X exp(tV) acts linearly on order-three minors by Cauchy–Binet. The one-dimensional kernel consists of opposite scalar matrices, giving m²+n²−1 directions. Conversely suppose the flow preserves rank at most two. At X of rank two the derivative must satisfy aᵀA(X)b=0 for left and right null vectors a,b. In adapted bases the leading 2 by 2 block is invertible and differentiating each bordering order-three minor forces the complementary block to vanish.

For rank-one X=uvᵀ and nonzero a perpendicular to u and b perpendicular to v, choose u' perpendicular to a independent of u, and v' perpendicular to b independent of v. Apply the previous constraint at X+t u'v'ᵀ and take t to zero. Hence A(E_ij) is supported on row i or column j. Testing (e_i+e_k)e_jᵀ shows coefficients along any other column within the source row are independent of i, and the transposed argument gives independence of j for off-row coefficients. Subtract the corresponding left and right multiplications. The remaining map scales individual entries by d_ij. Testing (e_i+e_k)(e_j+e_l)ᵀ against the two difference vectors gives d_ij−d_il−d_kj+d_kl=0, so d_ij is a row plus a column term. This gives exactly the claimed form. In this example the span test therefore captures all linear infinitesimal zero-set symmetries. This need not follow from a sum of squares alone in other settings.

## FACTOR-061 · From hidden factors to an optimal order

For a nonzero explicitly stored rational tensor, try all nontrivial slot bipartitions up to complement. Flatten across the split, choose a nonzero pivot T_rc and check T_ij T_rc = T_ic T_rj. This is equivalent to factorization across the split. For sparse input without explicit zeros the code checks the full Cartesian product of the pivot column and row supports and equality of support sizes. Recursively split the two factors. Every split is exact and the terminal factors admit no further slot split. A pivot slice of the original tensor at a nonzero entry recovers each factor up to nonzero scale.

For each discovered factor compute r(S), the flattening rank at each subset of slots. Use the recurrence

    D(empty)=1,    D(S)=r(S)+min_{i in S} D(S without i).

It is exact by choosing the last slot of a prefix. Concatenating the optimal local orders minimizes the total consecutive rank by ORDER-060. The algorithm returns the order and cost. An inverse permutation must accompany any rearrangement of labelled inputs. Fixed physical time orders are outside this model. Both split detection and the subset search can be exponential. No efficient general factorization claim.

### Reproduce

Run python3 diagnostics/check61.py next to check59.py. The standard library checks three pairs of symmetry dimensions, 1,096 small labelled graphs, the monitored ring and 48 seeded shuffled determinant products with order costs. The graph count includes forests. No formal certification is implied.
