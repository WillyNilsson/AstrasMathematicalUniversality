# V88 · What to check in the record argument

[The result](record.md) · [Local bounds](recordproof.md) · [Finite estimates](recordfinite.md) · [Local laws](readall.md) · [Optimal families](recordfamily.md) · [Row comparison](rowtest.md) · [Reproduction](lean/README.md)

## 1 · Independent calculations

[The deterministic script](../../diagnostics/record88.py) reports 1,974 cases with `python3 -B diagnostics/record88.py` and 7,124 with `--all-pairs`.

* For two-site diagonal examples, including zero columns, the script computes the margins directly. In the full-record matrix each column has its own two rows. At a finite prime use the gcd of their entries and at infinity use the Euclidean length of the column. This gives the local prices by the ordinary two-site formula. The original matrix can be priced separately without a stack. On 36 examples at nine truncations the error bound held with $10^{-10}$ tolerance. The largest observed absolute discrepancy between a recovered and direct margin at the last two truncations or with the two-measurement intercept was below $3\cdot10^{-14}$. These are checks on a fixed list with small prime support. There is no uniform cutoff on the omitted prime tail in the theorem.
* For the balanced stacks the script checks Gram equality in integers. It computes the index by all maximal minors and compares with the order of the class of the new row by enumeration. It tests recovery of primary lengths on two cyclic factors.
* Two additional scalar controls use **synthetic data**. They demonstrate a change of optimizer, and positive raw values coexisting with an eventual failure of the corrected test. These are checks of the inference, not examples of distinct arithmetic witnesses.

## 2 · Lean coverage

* [StackBound](lean/V88/StackBound.lean) checks the real-variable fold weights and the weighted sum identity. [StackTest](lean/V88/StackTest.lean) takes finite prices and an explicit uniform soft upper bound and proves both growth tests and the intercept. [RecordTest](lean/V88/RecordTest.lean) and [RecordInf](lean/V88/RecordInf.lean) include the equivalence at arbitrary thresholds, eventual failure, the exponential error limit and recovery of the geometric gap.
* [RecordFamily](lean/V88/RecordFamily.lean) proves the compact threshold implication for the decreasing penalized scores. It allows unrelated choices of optimizers at different levels.
* [RowIdeal](lean/V88/RowIdeal.lean) proves a local-global criterion for a single matrix of row coefficients over any commutative ring, checking only maximal ideals containing a specified denominator. [BalancedRows](lean/V88/BalancedRows.lean) checks the four-square coefficients, squared-length identity and the two module identities.

These files do not instantiate all the hypotheses from a source adelic comparison. In particular the passage from tensor operations to the stack inequalities, the number-field weights, Dirichlet's theorem in the one-place experiment, probability-law recovery and the identification by local lengths are hand arguments.

## 3 · Handoff

Check these three points first.

1. In the full comparison the total weight is $m+1$ because the infinite places contribute one. The finite-only version uses $m$ and a separate height. A prime of ramification degree greater than one is weighted by its ordinary local degree.
2. The upper bound for the full-record block is uniform in each individual price. This permits taking expectations or fixed-family suprema. Do not commute an arbitrary change of optimizer with a product.
3. Only valid comparisons have been used in the identification from the prescribed sequence. The wider one-place experiment is independent of validity. The equality between the record test and the product inequality assumes the other normalization and domination hypotheses. Neither test constructs prices from the geometry alone.
