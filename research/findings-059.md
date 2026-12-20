# Round 59 · Explaining a failed formula by recovering its squares

Draft for independent review. This follows V58. Cauchy–Binet, alternating multilinear forms, minors and singular-value approximation are classical. No literature priority or Lean verification claimed.

## SQUARE-059 · What the search can certify

Input is an expanded polynomial with anonymous variable numbers. For V58 we expand the difference using only Gram traces,

    (p_1³ − 3 p_1 p_2 + 2 p_3)/6,    p_j = tr((FFᵀ)^j).

The discovery procedure receives neither a determinant formula nor the matrix dimensions at its square-finding stage. Make a node u for each monomial with positive coefficient c(u²) on its square. Join different nodes u,v when

    c(uv)² = 4 c(u²)c(v²).

This is the coefficient test expected from an isolated cross term. In each component, start with a positive integer square root of the first diagonal coefficient and propagate candidate amplitudes by a_v=c(uv)/(2a_u) along a spanning tree. Expand all proposed squares and require coefficient-by-coefficient equality. Failure is inconclusive. The code targets integer square amplitudes. The method is incomplete for general sums of squares.

**Why the test matters.** The first implementation followed every nonzero cross term. It failed on the 4 by 5 transfer example. Two disjoint swaps can give multiple pairs with the same product. Their combined coefficient has magnitude four instead of two. Screening by the displayed equation corrected this failure. The example guided the revision and is therefore a regression test.

**Recovery claim.** For any nonempty sum of distinct squared minors of one order k≥1 of a generic rectangular matrix with independent variables, each with a positive integer square weight, this procedure recovers each weighted minor up to sign.

Indeed every determinant monomial is squarefree. A product of two such monomials is a square only if they coincide. Each node therefore belongs to exactly one minor, identified by its row and column supports. Products crossing supports cannot occur because each variable row and column degree in any product within a minor is zero or two. For two permutations in one minor, superpose their matchings. After removing doubled edges, the remaining graph is a disjoint union of r even cycles. Each cycle admits two choices of alternating edges for the first permutation. All 2^r ordered decompositions have the same product of signs because switching one cycle changes both signs by the same factor. Thus for weight w the coefficient has magnitude 2^r w. The equation selects exactly one-cycle differences between distinct nodes. These include all transpositions, hence connect the entire minor. Propagation gives the correct relative signs. For k=1 components are isolated. For exact implementation the integer root and re-expansion avoid floating point assumptions.

**Condition recognition.** Only after recovery does the program receive the variable-to-matrix layout. It tests that each monomial uses each supported row and column exactly once, that all row transpositions negate the polynomial, and that all row and column supports of the common size k are present. These tests imply that the roots are nonzero scalar multiples of all order-k minors by transitivity on permutations. The supplied rank criterion then returns rank at most k−1 for the zero set over the reals. The threshold is inferred. The interpretation of minors as a rank condition is supplied by the researcher. Recognition is deliberately specialized. A squared permanent passes square reconstruction and fails alternation.

| Input | Nonzero terms | Recovered squares | Rank ceiling |
|---|---:|---:|---:|
| V58, 3 by 3 |21|1|2|
| V58, 3 by 4 |84|4|2|
| V58, 4 by 4 |336|16|2|
| V58, 4 by 5 |840|40|2|

The transfer inputs det(FFᵀ) in shapes 2 by 5 and 4 by 5 give ten and five squares respectively, with ceilings one and three. These targets are structurally related by Cauchy–Binet. The general recovery proof concerns expanded polynomials and does not make expansion cheap.

## TAIL-059 · A quantitative interpretation

For nonzero real F normalize the squared singular values λ_i by their sum, sorting the resulting probabilities x_i in decreasing order. Write τ for the sum beyond the first two, the optimal squared Frobenius error of a rank-at-most-two approximation divided by ‖F‖_F². Put δ=(S_3−p_1 p_2)/‖F‖_F^6. Then

    2δ ≤ τ ≤ √(6δ).

In fact 6δ is the probability that three independent draws from x all differ, by the elementary symmetric polynomial identity in V58. Such a triple needs at least one draw outside the top two, giving 6δ≤3τ by the union bound. The second draw avoids the first with probability at least τ and the third avoids both with conditional probability at least τ, giving the other direction. Treat spectra of length below three by zero padding. For general k≥2 the same reasoning gives τ_(k−1)^(k−1) ≤ k! e_k(x) ≤ k τ_(k−1), with τ_(k−1) the mass after k−1 entries.

The exponents for k=3 cannot both be replaced by a single power giving two-sided constant-factor estimates. The spectra ((1−t)/2,(1−t)/2,t) and (1−2t,t,t) have τ=t for small positive t, while δ is of order t and t² respectively. This is a scale-free approximation guarantee, not an exact recovery of the distance from a single number.

## BLOCK-059 · Automatic search for alternating groups of slots

For an explicitly stored nonzero sparse real tensor on a common space, test which position swaps negate all coefficients. It suffices to check nonzero entries because a swap is an involution. Such swaps form cliques on disjoint groups since (ij)(jk)(ij)=(ik). Let group g have size m_g and a_g slots left of a chronological cut. Then

    cut rank ≥ Π_g binomial(m_g,a_g).

Choose one nonzero entry. Its indices within each group must be distinct by alternation. Independently choose which a_g of those indices to put on the left, filling each side in fixed order. The matching complementary assignments on the right give nonzero entries up to sign. Any mismatch forces a repeated index within a group, hence zero. This is a diagonal minor of the displayed size. Singleton groups contribute one. The bound is exact for products of full determinants on disjoint slot groups since each factor's flattening is a sum of binomial(m_g,a_g) rank-one terms by Laplace expansion, and the total flattening is their tensor product up to permutations.

For two order-four determinants, grouping the slots gives sum of ranks 31 and alternating the slots gives 126. The original slot chronology is held fixed during each search. All 96 assignments of two equal groups for sizes 2,3,4 were checked including exchanged names. This certificate needs actual swap antisymmetry. It can miss structure after independent changes of basis on the slots, and the general exponential question remains open.

## HINT-059 · Dependence with a sign

Use the two-site parity task from V58 with the same fair binary address X at both sites. Each site receives its own binary hint X XOR E_i. The joint errors are independent of X and of the source signs. Write p≥1/2 for each hint's probability of correctness and t for the probability both are correct. In correct, wrong order the joint table is

    [[t,p−t],[p−t,1−2p+t]],    2p−1≤t≤p.

Its determinant is t−p², the covariance of the two correctness indicators. With one classical bit per site and independent source sign pairs, the optimal bias is exactly max(1/2,t).

To see this, condition on shared randomness and give both hints to the decoder for an upper bound. As in V58 each site's absolute sign correlations lie in the positive ℓ1 ball for each hint. The objective has nonnegative coefficients and is separately linear in each response vector, so it suffices to choose one coordinate at each hint. This bound is attained without giving hints to the decoder by multiplying the two reported signs. The bias is then the probability both selected coordinates equal X. If either rule is constant it is at most 1/2, attainable by equal constants. Otherwise both rules follow or flip their hints, giving one of the four table entries. Only t can exceed 1/2 when p≥1/2.

At p=3/4 choose t=8/16 and 10/16. Determinants are −1/16 and +1/16, so their squares agree. Success probabilities are 75% and 81.25%. A squared determinant detects departure from independence here but discards a sign that matters operationally. This example does not classify general correlated feedback.

### Reproduce

Run python3 diagnostics/check59.py using the standard library. The 2,549 checks comprise four trace reconstructions, one permanent control, two transfer cases, 96 slot assignments, 2,401 spectra including the zero case in homogeneous form and 45 binary couplings. These are exact checks separate from the proof drafts.
