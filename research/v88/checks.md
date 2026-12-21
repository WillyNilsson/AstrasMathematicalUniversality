# V88 · Checks and handoff

The [replay instructions](lean/README.md) cover the separate Lean 4.36 comparison. The main repository retains its toolchain and established verification levels. All new entries are partial or conjectured. The hand proofs need independent review.

## A–B · Calibration and complete helpers

```sh
python3 -B diagnostics/check88.py
python3 -B diagnostics/check88.py --all-pairs
python3 -B scripts/numerics.py
python3 -B scripts/verify.py --registry-only
python3 -B scripts/verify.py
lake env leanchecker -v Astra
```

[check88.py](../../diagnostics/check88.py) uses the standard library only. Its quick run checks 7,271 cases. The extended run checks 83,036 cases, counted as follows.

* 4,396 cone and 33,468 intersection direction checks with exact rational arithmetic. The independent reports are put at the coordinate basis. We check all subsets through size three of the nonzero lattice points in $[-1,2]^2$, plus 500 seeded rational lists (seed 8801). Both directions of every normal to a difference of sites or proposed helper are tested. Within an angular sector the support functions and their orderings are linear. This includes coincident sites, entire segments in the convex hull and separation by a narrow cone.
* 44,135 samples over 455 positive four-gap patterns on a half-circle divided into 16 intervals. For a fixed smooth non-elliptic norm, 51 bisections locate the third boundary point to residual below $10^{-12}$. The second angle must increase and the fourth residual must attain both signs beyond $10^{-8}$. This tests the moving-point argument in one norm.
* 34 quartic checks, including all 32 sign choices of the sampled errors with tolerance $10^{-12}$, and two rational inequalities for the mismatch threshold.
* 1,003 checks of the optimized relay value, including 1,001 equally spaced distances from 0 to 2 with slack $10^{-14}$, the algebraic formula to $2\cdot10^{-15}$, and the strict improvement. The formal numerical inequality uses Lean rational enclosures.

**Review first.** Check the orientation and area step in [directions §2](directions.md), then the two mixed signs in [relay §2](relay.md). Verify that the bound concerns exactly the original two reports. The full translated experiment appears only in the calibration result and the derivation of the inherited lower bound. Keep the two separate when testing a new strategy.

## C · The crossing calculation

```sh
python3 -B diagnostics/crossing88.py
python3 -B diagnostics/crossing88.py --all-pairs
```

[crossing88.py](../../diagnostics/crossing88.py) uses integers and fractions throughout. There are 1,797 quick and 27,909 extended checks. In the extended run there are 81 tiny crossing checks, three rational inequalities rejecting the quartic norm, 27,096 checks of merged images and forms for powers through four (seed 8803), and 729 residual checks in a deliberately tilted quadratic geometry. A nonzero residual slope is consistent with the parallelogram law but violates the required limit.

**Review first.** For binary indices the identity $\delta_{ij}\delta_{ab}=(a-i)(b-j)+\delta_{ib}\delta_{aj}$ uses two rank-one cuts. With endpoints at the signed coordinate vectors the original costs four bits of wire. Each individual routing costs at most $2\sqrt2$ by placing its centers at the appropriate midpoints. Dropping the sum charge at finite size would therefore be wrong. Check that [Rates](lean/V88/Rates.lean) divides by the growing rate only after [Crossing](lean/V88/Crossing.lean) has included this charge. Then review the difference between equality of the duplicated experiments and a common upper bound for the unmodified ones.
