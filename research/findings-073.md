# V73 · A one-question obstruction inside a legal 1,000-slot prefix

OBSTRUCTION-073. Draft for review, conjectured in the registry. This concerns arbitrary legal affine pivot masks. Reachability under V71's greedy choice is open.

## A product identity

Let D(A) denote the minimum worst-case number of adaptive binary parity queries distinguishing a nonempty finite binary set A. An affine injection preserves D, since linear forms on its image pull back to affine forms, and forms on the original space extend along a left inverse. Known constant terms cost nothing.

    D(A × F₂^k) = D(A) + k.

The upper bound follows by asking separately. For the lower bound induct on the product size, omitting constant questions. A first parity involving a free coordinate allows its elimination on either answer. Each child is affinely equivalent to A × F₂^(k−1). Otherwise the question partitions A into A₀,A₁ with the free factor intact. At least one child has D(A_i) ≥ D(A)−1 by the definition of optimal depth. Apply induction in either case. Hence even adaptive questions mixing the factors cannot remove a deficit relative to counting.

## Finite obstruction

Take the 64 distinct seven-bit points listed in diagnostics/check73.py, found by local search for few zero coefficients. For q=1 through 127 the signed imbalance W(q)=Σ_{x in A}(−1)^(q·x) has the following exact histogram, independently reproducible by direct parity counts.

    W      −16 −14 −12 −10 −8 −6 −4 −2  2  4  6  8 10 14
    count    1   1   4   1  6 12 24 19 17 20 11  8  2  1

No first parity bisects A. Six binary questions would require two children of 32, so D(A)=7 by reading all coordinates. The product with five free bits has 2048 points and depth exactly 12. This also falsifies a universal extension of V72's split rule.

## Why this can occur after 983 queries

In fact every nonempty seven-bit set A can be realized with five additional free bits. Write the 15 free bits u=(x,v,z) in blocks of 7,5,3 from least significant upward. As in V71 fix slot 999 to zero. A query on pivot p and free mask q, padded to even size with the anchor, with reply b forces the pivot bit to b XOR q·u. Each such pivot contributes a signed character (−1)^b (−1)^(q·u) to the sum of signs over slots. Balance means total sign zero.

Build one transcript as follows.

1. Cancel each free bit with a complementary pivot.
2. For every seven-bit q include |W(q)| pivots with sign given by W(q), including q=0. Fourier inversion gives 128 times the indicator of A at x. Add 128 constant negative signs.
3. For each bit of z add two copies of its sign and two constant negative signs. Their sum is −4 times its bit value.
4. Fill unused pivot slots with opposite constant pairs.

For m=|A|, Parseval and Cauchy bound the absolute spectral sum by

    Σ|W(q)| ≤ m + √(127m(128−m)) ≤ 64 + 64√128 < 789.

The second inequality applies Cauchy to (m−64,√(4096−(m−64)²)) and (1,√127). Including the 30 free and complementary slots, 128 negatives and 12 z-control slots uses fewer than 959 of 998 slots. The absolute spectral sum is even since all 128 coefficients have parity m. Padding therefore fits exactly. The diagnostic checks the spectral budget of 828 slots for every m.

Before the anchor and last slot the signed sum is 128(1_A(x)−1)−4 wt(z). The anchor and final bit add zero or two. Balance is possible exactly for x in A and z=0, forcing the final bit to one. Hence all and only A × F₂^5 × {0} survive. The transcript is feasible, and every remaining parity is affine on these coordinates since the pivots are affine and the last bit is constant.

For the displayed witness the full spectral absolute sum is 684. Counting at this node suggests 983+11=994, yet the best continuation needs 983+12=995 in the worst case. This is a conditional statement for the constructed prefix. An optimal strategy starting from scratch can choose other questions.

## Reproduction and handoff

Run python3 diagnostics/check73.py and python3 diagnostics/recovery73.py. The latter checks all 32768 addresses by actual slot weights for the witness, a singleton, the full cube and a 37-point set. The surviving counts are 2048, 32, 4096 and 1184. Both programs use the standard library. The fixed witness suffices for verification regardless of how it was found.

Review the product identity and the two remaining signs first. Next seek invariants of the mask-selection rule itself. Any argument using only balance, the affine pivot format and a 2048 cap must contend with this example. The example says nothing about whether all strategies need 995 queries.
