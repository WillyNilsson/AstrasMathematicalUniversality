# V72 · Exact conditional depth on five complete continuation trees

TAIL-072. Computational research draft, conjectured in the registry. The 994 upper bound for all inputs remains open.

## A sufficient rule

For m distinct binary points, consider a decision tree whose splits differ in size by at most one, with gap two allowed only when m>2 and m≡2 modulo four. Every leaf depth lies between floor(log₂ m) and ceil(log₂ m). Indeed if 2^a≤m≤2^(a+1), a≥1, the children lie between 2^(a−1) and 2^a. For gap two the distance to either endpoint is at least two, taking m=2 separately. Induction proves the claim, with m=1,2 immediate. Powers of two must split exactly. This gives minimum worst-case depth by counting.

At an exceptional node, if XOR of all points vanishes, every parity hits an even number of points, while half the population is odd. Hence gap two is optimal there. For example {0,1,2,4,8,15} has absolute imbalance two for every nonzero four-bit mask. Universal perfect halving already fails on six points.

## Experiment

Take V71's five deterministic examples. Keep only the first 979 replies for each. The two structured inputs and three seeded inputs yield distinct transcripts. For each free address five slots are still unspecified, so the exact mass is the sum of C(5,500−w) over the addresses of assigned weight w, including the free bits. Enumerate both replies at each of the four remaining V71 pivots. After those pivots the last bit is forced. Each surviving address now specifies one partition, with the anchor zero. Check the sum of all 16 masses against the earlier count.

For each of these 80 sets enumerate the whole greedy suffix tree by direct parity counts. Scan masks numerically, skipping deleted coordinates, and keep the first with smallest absolute imbalance. Stopping at gap zero or one is exact. Deleting the highest selected bit preserves injectivity within a child and preserves numeric mask order when the remaining coordinates are compressed. Thus this implements V71's suffix independently of its Walsh transform. Each split partitions distinct addresses, so counting singleton leaves verifies every completion. The last column counts nodes with gap two.

    root   mass   min/max after 983   total 993   total 994   exceptions
      1   26387      1643 1662          6381       20006          18
      2   26364      1640 1661          6404       19960          23
      3   26461      1643 1665          6307       20154          18
      4   26520      1648 1669          6248       20272          22
      5   26574      1645 1675          6194       20380          19

All 100 exceptions had zero XOR and size two modulo four. Each mass exceeds 2^14, so 15 more queries are necessary in the conditional worst case. All 132306 completions used either 14 or 15 more. These are exhaustive results below five selected roots only. They are highly correlated and provide no population success estimate.

Run python3 diagnostics/check72.py for the integer brackets and six-point obstruction. Separately run python3 diagnostics/recovery72.py with NumPy 2 to reproduce all counts, including every exception and all leaf depths. The routine registry diagnostics exclude the NumPy traversal.

Handoff. Determine whether the split rule is forced by the greedy prefix. Separate the restrictions imposed by the mask selection algorithm from those imposed merely by affine pivot equations and balance.
