# V81 · Fisher information and balanced graph partitions

COVER-081. Research draft for independent review. This addresses V80's local-to-global question at a single time, with an exact reduction valid across all times. No novelty or Lean claim.

## A two-way transformation

Let N=2^d states be uniform and require identification in d arbitrary noiseless binary questions. At time t each cell has size L=N/2^t. Every equal-size partition can occur at this one time, by encoding the block and the position in it. Across times the partitions must refine one another.

For centered score vectors s_i with no nuisance parameters, trace of reported Fisher information is

    I_t = (Σ_i ‖s_i‖² + 2 Σ_{i<j in the same cell} ⟨s_i,s_j⟩)/(NL).

This follows by expanding the squared cell sums in V80. View the inner products as edge weights. Adding a common constant to all off-diagonal weights leaves the ordering unchanged because exactly N(L−1)/2 edges are internal. Thus one nonnegative weighted graph suffices for all times. Weighted sums across times must include the scaling 2/(NL).

Conversely take any undirected loop-free graph with nonnegative edge weights w_e and total edge weight W. In a finite exponential family give edge e its own statistic √w_e times the indicator that the state is an endpoint. At zero parameter the law is uniform. Centering subtracts 2√w_e/N. Let W_in denote the total internal edge weight in a partition. Then

    I_t = (2W+2W_in)/(NL) − 4W/N².

Indeed the endpoint counts over cells for each edge sum to two and their squares sum to four for an internal edge and two otherwise. The score family may be redundant. Restricting to the span of the centered row vectors by an isometry preserves every squared norm and removes redundant parameter directions. These reductions preserve all optimal partitions and their compatibility. They concern trace in a chosen parameter scale at the uniform point. They need no graph regularity and make no assertion about Fisher matrix order.

## Symmetric counterexample

Number the states cyclically from 0 to 15. Use edge weight one at cyclic distance four, weight two at distances five and seven, and zero otherwise. The total is 80. Consider time two, when four cells of size four are required. The maximum internal weight of one cell is nine. There are exactly 16 maximizing cells, the translates of {0,2,7,11}. Each vertex belongs to four of them. Thus a fractional cover giving weight 1/4 to each maximizing cell covers every vertex exactly once and achieves internal weight 36. No fractional cover can do better since its coefficients sum to four.

An actual partition achieves at most 34. Among the 560 unordered triples of maximizing cells, exactly 16 triples are disjoint, and the remaining four vertices always have internal weight four. Any partition using at least three maximizers therefore scores 31. With at most two maximizers the bound is 9+9+8+8=34 by integrality. The following partition attains 34.

    {0,4,11,15}   {1,6,8,13}   {2,7,9,14}   {3,5,10,12}

The local trace bound is 19/8 while the actual optimum is 37/16, a gap of 1/16. Regularity makes the local score depend only on internal weight. Even exact fractional coverage cannot assemble the local optima into one decision tree. A recorded random choice of valid trees gives a convex combination of their traces, so it cannot attain the fractional bound either.

## Reproduction and limits

Run python3 diagnostics/recovery81.py to search cyclic weights in {0,1,2} with a filter on the number of maximizers, and to optimize the fixed instance by recursively removing a cell containing the first remaining vertex. The filter is for discovery only. Run python3 diagnostics/check81.py for a separate certificate using all 1820 cells, direct centered endpoint means, all maximizing triples and the displayed witness. These computations use integer arithmetic.

Handoff. V79 gives a pairing test for fixed labels. V80 finds inconsistent choices along a path. V81 shows another failure even at one time, when individually attainable cells do not tile the population. A sufficient condition for assembling paths in a translation group is a nested chain of maximizing subgroups, since their cosets form nested partitions. Translation symmetry alone is insufficient. Determine whether other symmetry classes force exact assembly.
