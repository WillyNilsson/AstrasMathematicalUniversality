# Growing width · proof status and handoff

[Statement](short.md) · [Short sums](shortproof.md) · [Sign systems](shortsigns.md) · [Joint track](lean/README.md)

## 1 · What is checked

The [seven modules](lean/V88/ShortBall.lean) use the pinned Lean 4.36 track.

| Module | Checked part |
|---|---|
| [ShortBall](lean/V88/ShortBall.lean) | The signed sum set, support and total integer cost, addition and subtraction. |
| [ShortPack](lean/V88/ShortPack.lean) | Disjoint translates and the repeated choice of a smaller subset, for arbitrary additive commutative groups. |
| [ShortBox](lean/V88/ShortBox.lean) | The bounding box and `V88.Short.box_select`. Use $d=1/\delta$, $R=2^b$, $a=2^{b-L}$, $k=L$, $H=2^{4Kn}$. |
| [ShortGap](lean/V88/ShortGap.lean) | Elimination for a proposed relation by clearing a product of bounded integers. |
| [ShortCommon](lean/V88/ShortCommon.lean) | `V88.Short.common`, the preceding argument directly on one additive reading for each large subset of rows. |
| [ShortMass](lean/V88/ShortMass.lean) | `V88.Short.mass`, orthogonality and the bound on the number of rows for any bounded simultaneous column readings satisfying the half-sum inequality. |
| [ShortFrequent](lean/V88/ShortFrequent.lean) | The half-sum inequality by counting infrequent patterns. |

In `common` use the readings $(z_0-\sum_\nu\sigma_\nu b_\nu(y) z_\nu)/D$ on integer vectors $z$. The relation index type consists of **only the rows in a proposed short inconsistency**. Its size is at most $s$. For `frequent` use the whole type of $2^m$ patterns. The distinction affects the power of $R$ in the proof. The translation, constant estimates, Cramer argument and final assembly remain hand proofs. The earlier [four-site Lean calculation](lean/V88/WalshArray.lean) is a different result with a different lower bound.

## 2 · Reproducible checks

Run `python3 -B diagnostics/short88.py` for 2,376 cases or `python3 -B diagnostics/short88.py --large` for 14,056. The [script](../../diagnostics/short88.py) uses integers and exact fractions, seed 880263. In the large run, 4,727 tests find a represented multiple and 337 inspect disjoint translates. There are 1,397 bounded solutions, 979 inconsistent systems, 6,300 denominator checks and 316 parameter checks. The sign cases include every subset through three coordinates and deterministic samples through ten. The parameter sweep checks sufficient inequalities at an integer upper rounding of the stated threshold. It does not replace the strict real inequalities in the proof.

## 3 · Handoff

Try breaking the argument with repeated rows, vanishing coefficients, columns of rare patterns, negative integer carries and different powers in the denominators. A bound on the numerator alone would not ensure the common short-sum box. For a separate question, if both arithmetic errors vanish, can one remove **all** height restrictions by testing only where compatible sign equations hold?
