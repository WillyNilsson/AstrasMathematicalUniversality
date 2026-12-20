# V70 · Linear address tables for near-optimal adaptive recovery

LINEAR-070. Research draft, conjectured in the registry. No formal verification or priority claim.

For sufficiently large even n in V69's balanced, noiseless two-block model, an address table of size N=2^ceil(log₂ n) suffices for n−½ log₂ n+O(1) adaptive entry queries. This is within a constant of counting. The exact binomial workspace has a separate bit cost.

## Binomial estimates

Use V69 notation c_j, f_j, B_r and L_r. The supplied Codex suggestion B_r ≤ 2^r/r follows by symmetry and summing the binomial row from j to r−j for j≤r/2. Every term is at least c_j and r|f_j|=(r−2j)c_j. With V68's peak estimate alone and rounding scale S=N, the resulting error after all halvings is O(√N log n). Balancing this against N/√n indeed allows order n(log n)² addresses.

The useful extra estimate is

    L_r = max_j c_j (r−2j)²/r² ≤ 16 · 2^r / r^(3/2).

By symmetry take s=r−2j≥0. For s≤√r use max c_j ≤ 2^r √(2/r). Indeed the normalized central coefficient at r=2t is the product of (1−1/(2i)) over i=1,...,t, at most exp(−½ Σ 1/i) ≤ 1/√(t+1). For odd r=2t+1 the normalized maximum cannot increase from 2t by averaging. For s>√r use the second moment Σ_l (r−2l)² c_l = r 2^r from the variance of r independent fair signs. Indices l=j through j+floor(s/4) have c_l≥c_j and r−2l≥s/2. Thus r 2^r ≥ s³ c_j/16, giving the estimate.

## Propagation with rounding

At r remaining slots write m_r for the actual candidate count. Round f at the N addresses to nearest multiples of B_r/S. Use V68's conditional choice on the scaled integers. Splitting a table into halves a,b and keeping the shorter of a+b and a−b never increases squared norm by the parallelogram identity. The surviving scalar is the rounded Walsh coefficient for the chosen mask. In original units rounding increases the norm by at most √N B_r/(2S) and changes the selected coefficient by at most N B_r/(2S). V69 gives

    2 m_{r−1} ≤ m_r + √(m_r L_r) + N B_r/S.

Set S=N, k=ceil(log₂ n), R=n−1−k and y_r=m_r/2^(r−1). Initially y_R=2N C(n,n/2)/2^n=O(N/√n). Dividing by 2^(r−1) gives

    y_{r−1} ≤ y_r + 4√2 √y_r r^(−3/4) + 2/r.

Sum from R down to any index attaining the maximum Y of y. Since Σ r^(−3/4) ≤ 4 n^(1/4),

    Y ≤ y_R + 16√2 √Y n^(1/4) + O(log n).

Absorb the middle term using ab ≤ (a²+b²)/2 with a=√Y. Hence m_1 ≤ Y = O(N/√n + √n + log n) = O(√n). Weighting matters because the cost of a new split falls as the remaining population shrinks.

For the suffix V66 gives m'≤(m+√m)/2, so √m'≤(√m+½)/√2. After ceil(log₂ m_1) steps the square root is at most 1+1/(2(√2−1)) < √5, leaving at most four candidates. Two further splits suffice by padding to four in dimension at least two and applying the same integer bound, then bisecting two. Exhausting coordinates earlier identifies the point. Adding n−k−2 prefix queries gives the stated result. Stirling's estimate for C(n,n/2)/2 gives the matching counting bound up to O(1).

The prefix uses O(nN) address operations with O(log n)-bit scaled data and dot products since squared norm is at most NS². Suffix transforms cost O(N log N) operations over shrinking cubes. A row of O(n) exact binomials needs up to O(n²) bits. Stream rows downward by C(t−1,j)=C(t,j)(t−j)/t for j<t. Computing scales and ratios also involves large integers. No linear total bit-space or quadratic bit-time claim follows.

## Finite check and limits

For n=1000 use separate finite parameters k=15, S=2^20. V69's weighted and peak minimum with error rounded up to ceil(NB_r/S) gives after 983 queries and then eight suffix splits

    2474 1260 646 334 175 93 51 28 16.

In dimension seven pad to 16. In the absence of a bisecting nonzero mask, the even-hit hyperplane of 64 masks has at least 16 masks with imbalance divisible by eight including zero. Indeed on this hyperplane 1+C(hit count,2) modulo two is a quadratic polynomial equal to one at zero, supported exactly where hit count is divisible by four. A maximal-degree monomial survives every fixing of the other bits, giving odd support in each resulting subcube and at least 2^(6−2) hits (V66). Total energy would be at least 16²+15·64+48·16+64·4=2240 > 128·16. Thus halve to eight. V69's suffix bounds give 8 → 4 → 2 → 1 in dimensions six through four. Total 983+8+4=995. Counting requires 994 in the worst case. With k=14 this certificate reaches 18 in dimension seven, too many for four binary answers. This does not exclude a sharper strategy.

Run python3 diagnostics/check70.py for integer checks through r=1000 and both vectors. Run python3 diagnostics/recovery70.py with NumPy 2 for the same two structured and three seeded cases as V68. All recovered correctly in 994, 994, 994, 993, 994 queries. The scaled squared norm is at most 2^55, bounding even the absolute dot product sums within signed 64 bits. These five samples do not settle the gap.

Handoff. Review the two rounding errors and the normalization independently. For 994 queries with these parameters, eight suffix splits would need to leave at most eight points for three more questions. Investigate which address sets can actually arise before assuming arbitrary subsets are sharp.
