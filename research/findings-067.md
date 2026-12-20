# Round 67 · Executable balanced recovery and the cost of refitting

Draft for independent review. V66 supplies the terminal bisection argument. Classical tools include character sums, difference constraints, least-squares projections and partial regression. No novelty or Lean verification claim.

## EXEC-067 · A 96-query implementation without a full candidate list

Assume the V64 balanced parity promise on 100 slots and noiseless entry queries. Complement the labels so slot 99 is zero, using zero-based indices. A query on an even subset returns the parity of the labels after decoding the two possible entry values. We may include the anchor to make any query even. Keep the first k=21 labels free, written u, with N=2^k assignments. Initially w(u) is their Hamming weight.

**Prefix.** With r unassigned bits after the free and already processed slots, the number of completions is

    M = Σ_u binomial(r,50−w(u)),

where out-of-range coefficients are zero. Query the next bit XOR q·u. If the reply is a then that bit is a XOR q·u, so each w(u) can be updated. Before querying, the signed difference of child counts is the Walsh coefficient at q of

    f(u) = binomial(r−1,50−w(u)) − binomial(r−1,49−w(u)).

Compute all coefficients by a fast Walsh–Hadamard transform and minimize absolute imbalance. Here q=0 is allowed since the next bit occurs separately. Put B_r=max_j |binomial(r−1,j)−binomial(r−1,j−1)|. Orthogonality gives mean squared imbalance Σ_u f(u)²≤N B_r². Therefore the larger child has size at most

    floor((M+floor(sqrt(N B_r²)))/2).

Start at M=binomial(99,50) and iterate for r=78 down to 2. The resulting integer upper bound is 339,225 after 77 queries. The last label is determined for each feasible assignment because w must be 49 or 50. All prefix calculations fit signed 128-bit arithmetic since even intermediate transform sums are bounded by 2^21 times 2^77. The explanatory square root recurrence uses Python integers.

**Suffix.** Now only a subset of the 21-bit cube remains. Use indicator transforms to select the most balanced nonzero mask, ask it on the corresponding free coordinates and remove one pivot bit of the query. The remaining coordinates still distinguish the child because the missing bit follows from the answer. Preserve the original representative for decoding. V66's nonzero-mask bound gives the following caps after queries 77 through 91.

    339225 169879 85128 42697 21443 10788 5441 2754 1400 717 370 193 102 55 30

The V66 terminal lemma gives 30→16→8→4→2→1 using the final five queries. A best split always does at least as well as the existence bound, including on smaller sets by padding. When only one representative remains, replay the stored formulas to recover every bit. Thus the worst-case count is 96 by the binary counting lower bound. This proof depends on the V66 terminal argument. The prefix cap alone is insufficient.

The method spends O(77 k 2^k) arithmetic operations in the prefix and O(k 2^k) in the suffix, with O(2^k) words plus the query history and binomial table. The main prefix transform takes 32 MiB plus a 2 MiB weight array. This makes the particular 100-slot bound executable. No polynomial-time guarantee in general n follows. The search is adaptive, with the hidden labels confined to an entry oracle and the final correctness comparison. Five direct runs on contiguous, alternating and three seeded shuffled partitions used 95, 96, 95, 95 and 96 queries. Timings are local observations. The Python diagnostic checks prefix split counts against direct enumeration on every visited branch at four smaller sizes.

## SHEAR-067 · Exact interaction law for coordinate shears

Consider transports I+a_ij e_i e_jᵀ with i≠j, a_ij nonzero. Let K be the worst metric length multiplier over transports and inverses. Impose cond(G)≤L in the displayed coordinates. Write R=√L. For each transport draw an edge i→j of weight w_ij=|a_ij|. This direction records the inequality below. For a path or cycle P let w(P) be the product of its weights. For a nonempty family the optimum is given by

    δ = max{ max_simple_cycles w(C)^(1/|C|),
             max_nonempty_simple_paths (w(P)/R)^(1/|P|) },
    K_min = (√(4+δ²)+δ)/2.

Ignore empty maxima. The formula uses the specified coordinate-shear family. It does not cover arbitrary unipotent matrices.

**Proof.** Transform to orthonormal coordinates by G^(1/2). Each rank-one increment is an outer product of orthogonal vectors and so is an ordinary planar shear of amplitude w_ij √(G_ii (G^−1)_jj). On that plane the two singular values are reciprocal and the larger minus its reciprocal is the amplitude. Other directions are fixed. By Cauchy–Schwarz (G^−1)_jj≥1/G_jj. Replacing G by its diagonal cannot increase any amplitude or worsen its spectral condition number. Thus optimize over diagonal metrics with axis lengths s_i between 1 and R, up to scale.

The constraints w_ij s_i/s_j≤δ imply both bounds by multiplication along a path or cycle. Conversely set s_j to the maximum product of w/δ along walks ending at j, including the empty walk. Cycles cannot increase a product, so simple paths suffice. Then 1≤s_j≤R, and extending a maximizing walk by one edge proves every required inequality. This constructs an optimizer. Logarithms turn the test into standard difference constraints.

**Examples.** For unit weights and an acyclic network with longest path length l, δ=L^(−1/(2l)). Thus the conditioning needed for K≤1+ε grows as ε^(−2l) for small ε. Any directed unit cycle forces K≥(1+√5)/2 even with unlimited condition budget, attained by the identity. Even two individually arbitrarily accurate shears can have this obstruction together. In 250 seeded small networks, simple-path and cycle enumeration was compared with independent relaxation at the predicted optimum and a strictly smaller trial in log coordinates. These checks test the graph optimization, not the reduction from general metrics.

## CORRECT-067 · A constrained conjecture-repair experiment

Let U represent directions that may be adjusted freely during a fit. Let H represent directions hidden by an observation. In the first experiment each is a line with nonzero spanning vectors u,h. Before hiding, the residual is r=(I−P_U)x. After hiding, project away H and refit the projected U. The program measures the drop A in squared optimum error by these two least-squares computations. A tempting estimate is B=‖P_H r‖². Use t=⟨u,h⟩²/(‖u‖²‖h‖²).

The search starts with an orthogonal example and fits the smallest denominator degree in the supplied grammar A(1+Σ c_j t^j)=B, degree at most two. It first returns A=B. It enumerates nonzero two-bit vectors for a failure and finds x=(0,1), u=(1,0), h=(1,1). Here A=1, B=1/2 and t=1/2. Fitting again gives c_1=−1. The corrected formula A=B/(1−t) passes 500 seeded exact comparisons in dimensions three through seven for independent lines. If t=1, A=B=0 and division is invalid.

The overlap feature, grammar, initial sample, fit objective and counterexample domain were human choices. The program selected the degree and coefficient and found a counterexample. The proof and extension to subspaces below are analytic. This is a supervised recovery of a partial-regression identity, not autonomous invention of a theorem.

## PROJECT-067 · One projection formula for loss after refitting

Let U,H be arbitrary subspaces of a finite-dimensional real inner-product space and put Q=I−P_U, r=Qx. Measuring only the projection onto H-perp and allowing a new fit in U gives

    min_{u in U} ‖(I−P_H)(x−u)‖²
       = dist(x,U+H)² = ‖r‖² − ‖P_(QH) r‖².

The first equality minimizes over hidden offsets as well. The second uses U+H=U orthogonal sum QH. For one-dimensional H the lost term is ⟨r,h⟩²/‖Qh‖² when Qh is nonzero. This proves the correction formula. It also explains why measuring raw overlap with H can underestimate the loss. Minimizing over H alone after fixing the old fit is a restriction of the joint minimization.

**Exact boundary for the simple conjecture.** The naive loss ‖P_H r‖² works for all x exactly when P_U and P_H commute. Commutation gives QH contained in H and the projections agree on U-perp. Conversely take r in QH, so true loss equals ‖r‖². Equality forces r in H. Thus H is invariant under Q, and self-adjointness gives invariance of its orthogonal complement as well. The two projections commute.

**Applications and limits.** For graph repair U is the potential-difference space and H the kernel of the triangle map. Since U⊆H, QH is the invisible cycle space. The remaining cost uses the orthogonal projection determined by the readings, equivalent to V61's pseudoinverse calibration. For statistical scores use the probability-weighted inner product, U the nuisance score span and H the kernel of conditional expectation onto reports. Then the formula describes the drop in efficient Fisher information after reporting and nuisance refitting. With U=0 it reduces to V66. For matrix approximation a fixed allowed column space gives a linear U. Optimizing over column spaces for a rank constraint changes U, so a single fixed projection does not generally solve that nonlinear problem. The identity assumes the observed norm is the quotient norm. Raw sensor scaling can require a separate metric correction.

### Reproduce

Run python3 diagnostics/check67.py with the standard library. The 756 cases include one cap calculation, four small-tree checks, 250 networks, one refit experiment and 500 validation triples. Compile the separate executable with g++ -std=c++17 -O3 -Wall -Wextra diagnostics/recovery67.cpp -o /tmp/recovery67 and run /tmp/recovery67 5. The C++ program uses GCC 128-bit integers and builtins. The standalone executable is outside the Python suite.
