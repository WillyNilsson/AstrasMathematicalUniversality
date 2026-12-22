# V88 · Checks on the three cuts

[Setup](marks.md) · [Finite inequality](markscale.md) · [Comparison build](lean/README.md)

## 1 · What is mechanized

* [PairBalance](lean/V88/PairBalance.lean) checks the six affine scores paired by complementary bases, simultaneous centering, the lower bound against every choice of shifts when averaged at opposite momenta, and the two-site specialization. Taking expectations and identifying pressures are hand steps.
* [TwoEnds](lean/V88/TwoEnds.lean), [PrimeMass](lean/V88/PrimeMass.lean) and [MarkedProduct](lean/V88/MarkedProduct.lean) prove the two scalar limits, their finite prime sums and the three-term combination with Mathlib's natural radical. [MarkedEstimate](lean/V88/MarkedEstimate.lean) proves `V88.Mark.scales_iff` with the same positive constant written as $\exp C$. It does not import an abc estimate. It starts from the explicit prime sum, so it does not prove the passage from matrices to that sum.
* [WedgeTail](lean/V88/WedgeTail.lean) proves the exponential moment and the bound for any submass of the binomial squares, with a free parameter. [RankTail](lean/V88/RankTail.lean) checks the bound on summed weighted logarithmic rank losses under the deficit and budget hypotheses, the budget arithmetic, and absorption. The integer matrix identities, survival in small characteristic, estimates using singular values and the finite reformulation are hand arguments.

## 2 · Reproducible tests

Run `python3 -B diagnostics/marked88.py` for 2,214 checks. Add `--all-pairs` for 9,458. [Source](../../diagnostics/marked88.py). No random inputs.

* Loop over coprime $1\le a\le b$, $a+b=c<10$ in the short test or $c<18$ in the larger one. At lengths two and four construct the same four-leg tensor by actual signed color determinants, regroup all three ways and compare the rank, first and second divisors and the gcd of maximal minors with the proposed color blocks. At nine primes through 23 also compare every order by a second local elimination.
* The longer run adds the block calculations at length six. Use integral elementary operations to a diagonal, without relying on sorted divisibility. The gcd of all maximal minors is then the product of nonzero diagonal entries in absolute value. The outside-prime product is retained exactly by removing common factors with the intended mark until coprime. This check is **not** limited to the nine primes. Check both inequalities for the logarithmic height and the outside budget to absolute tolerance $10^{-10}$. Rank bounds are integral and the log-ratio control uses $10^{-12}$.
* Include the explicit extra prime 5 at length two and the case $a=b=1$ where a rational matrix can itself lose rank. Sample the prime formula at $d=0.01$ with absolute tolerance $10^{-12}$ for the radical approximation. At $d=0.5,1,10,1000$ require the proved interval for the height with absolute tolerance $2\cdot10^{-11}$. The finite samples do not certify the limiting claims.

## 3 · Handoff

Check the signs in the three complementary products and the cancellation of $\det(B)^n$ **before** reducing the matrix at a prime. In [the outside bound](marktail.md) the gcd concerns the actual rank even when the determinant vanishes. Check why independent alternating vectors survive in characteristic two. In [the fixed-length equivalence](markscale.md), constants can vary with length but cannot vary with the triple.

A next question is whether the information discarded by treating the three cuts independently can be recovered by measuring the four legs at distinct locations. Any claimed inequality should distinguish true complementary minors from three unrelated diagonal matrices. Comparing the data of the two published approaches on these tests is separate from deducing an abc bound from the tests alone.
