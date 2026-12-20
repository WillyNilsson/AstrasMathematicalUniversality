# V71 · Small integers suffice throughout recovery

WORD-071. Conjectured in the registry pending review. No priority or Lean claim.

Keep V70's even n, balanced two-block promise, noiseless adaptive entry queries, complement convention and free-address algorithm. For sufficiently large n take N=2^ceil(log₂ n), S=N and guard D=2N. The algorithm uses O(n log n) working bits and O(n²) word operations with O(log n)-bit integer arithmetic including division. It retains n−½ log₂ n+O(1) queries. This removes V70's row of large binomials from online recovery. The independent finite certificate still uses exact large integers.

## Computing a query

Put t=r−1, H=C(t,floor(t/2)). Start at j=floor(t/2) with v_j=SD. March toward zero by v_{j−1}=floor(v_j j/(t−j+1)). Reflect by v_{t−j}=v_j and extend by zeros. The exact target z_j=SD C(t,j)/H obeys the same recursion before flooring. Every ratio used is at most one. Hence 0≤z_j−v_j≤r by induction, including reflected entries. Both errors have the same sign, so differ by at most r. Round (v_j−v_{j−1})/D to nearest integer b_j. Then

    |b_j − S f_j/H| ≤ 1/2 + r/D ≤ 1,     |b_j| ≤ S.

A warning about discarding precision too early. For r=11, S=29 and D=1 the descending row starts 29,24,13,4,0,0. At j=1 the difference is zero while the target is 29·9/252 > 1. This falsifies the unit-error estimate without a guard.

Apply conditional norm reduction from V70 to b on the addresses. In original units the input norm changes by at most √N H/S, and evaluating the selected coefficient costs at most another NH/S in error. Thus

    2 m_{r−1} ≤ m_r + √(m_r L_r) + 2NH/S.

With y_r=m_r/2^(r−1), the new additive term is at most 4/√r by V70's central bound applied at r−1. Its sum is O(√n). As in V70 the running maximum satisfies Y≤O(√n)+O(n^(1/4))√Y, hence Y=O(√n). The suffix argument there applies unchanged.

For each of O(n) pivots compute one O(n)-entry row, choose a mask by O(N) scalar work, and update all weights. Parities for a fixed mask can be tabulated in increasing address order by shifting off one bit. Store the pivot mask and reply per step, including the anchor convention implicitly. Row products are O(n³), and squared norms and absolute dot-product sums are O(NS²) by norm reduction. Suffix transforms use O(N log N) operations in total. The state fits O(n) words. This complexity describes the algorithm, excluding the external oracle. A literal Python integer representing a full n-bit query uses multiple words.

## Finite certificate

For n=1000 take k=15, S=2^20 and D=2048. Use the smaller of N B_r² and M L_r under the square root for a cap M. Round the square root down and 2NH/S up before integer halving. The caps after 983 queries and then eight suffix splits are

    2477 1262 648 336 176 94 51 28 16.

The four-query finish in V70 gives 995. Charging only NH/S would give 2475 at the prefix, but omits a rounding contribution in this proof. The code uses 2477. Squared norms are at most 2^55, so signed 64-bit dot products suffice. The row generator itself uses Python integers of bounded size here.

Run python3 diagnostics/check71.py to compare 485602 entries with exact Pascal rows and check the cap vector. Run python3 diagnostics/recovery71.py with NumPy 2 to repeat the five V70 examples. Prefix sizes were 1650, 1641, 1645, 1669, 1661 and costs were 994, 993, 993, 994, 994. No worst-case inference from the samples.

Handoff. Audit the signed rounding error and operation model. Check all suffixes of these transcripts before drawing conclusions about the remaining one-query gap.
