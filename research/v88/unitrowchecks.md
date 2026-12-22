# V88 · Checks for exact and bounded readings

[Statement](unitrow.md) · [Proof and examples](unitrowproof.md) · [Number-field proof](unitrowfield.md)

## 1 · What is formalized

The [separate joint Lean track](lean/README.md) contains the following steps under `V88.UnitRow`.

| Files | Scope |
|---|---|
| [UnitEuclid](lean/V88/UnitEuclid.lean), [UnitReal](lean/V88/UnitReal.lean) | Effective Euclidean approximation for a single integral direction, rational approximation, phase and transfer to the crossing |
| [UnitReach](lean/V88/UnitReach.lean), [UnitPeriod](lean/V88/UnitPeriod.lean) | Stable residue sets, generation and reaching the class of 1 in fewer than $m$ steps |
| [UnitRows](lean/V88/UnitRows.lean), [UnitJoin](lean/V88/UnitJoin.lean) | Cauchy–Schwarz and an exact reading at radius $2R^2\|D\|_2$ |
| [UnitChoice](lean/V88/UnitChoice.lean), [UnitSquare](lean/V88/UnitSquare.lean) | Finite alternative through the four-index equality array `square` |
| [UnitLoss](lean/V88/UnitLoss.lean) | `detect` applies the earlier numerical test with explicit loss to that alternative |
| [UnitSharp](lean/V88/UnitSharp.lean) | Necessary size of a marked coordinate in the example |

In `detect` the input `valid` is a numerical survival hypothesis on each sufficiently close approximation. The identification with geometric sizes and prices uses [toleranceproof §§1–3](toleranceproof.md), in particular the impossibility of (6), and $c\ne0$. Those steps and the field results remain hand arguments. The effective Kronecker theorem is used from the pinned library. The ideal and field applications have no formal verification claim.

## 2 · Exact controls

Run `python3 -B diagnostics/unitrow88.py --large`. The larger run makes 16,669 counted checks including 2,912 prime tests, 3,074 short-row cases, 675 square examples and 9,999 integer phases. Nine of the successful combinations have no individual unit reading in the given set and are counted again as a separate check. All comparisons use integers. In particular the least possible absolute marked coordinate in the example is checked by reduction modulo $AB+2$. These controls test arithmetic statements independently of the price hypothesis.

## 3 · Handoff

Check the passage through a single prime in the exact case, the two distinct dual lattices in the field proof and the dependence of the input bound on the height of an **integral** representative. The leading open point is whether existence of unbounded readings follows through to a short reading from geometry alone. A way to test this is to ask how large a radius can be made completely uninformative if the real-error condition fails. The two examples in [the proof](unitrowproof.md) impose different limitations.
