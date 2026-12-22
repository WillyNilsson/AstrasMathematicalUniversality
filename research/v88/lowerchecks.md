# V88 · Scope of the lower comparison and handoff

[Statement](lower.md) · [Proof](lowerproof.md) · [Retention](lowermarks.md)

## 1 · What is checked

The [Lean 4.36 track](lean/README.md) checks an abstract theorem in namespace `V88.Lower`.

| Source | Content |
|---|---|
| [LowerRule](lean/V88/LowerRule.lean) | Relation and branching laws, infimum of supply prices, monotonicity and subadditivity |
| [LowerRate](lean/V88/LowerRate.lean), [LowerJoin](lean/V88/LowerJoin.lean) | Fekete regularization, exact powers and retention of the branching constant |
| [LowerShift](lean/V88/LowerShift.lean) | Decreasing auxiliary costs, additivity against one chosen factor and preservation of previous additivity in the required value |
| [LowerSelect](lean/V88/LowerSelect.lean) | Compact minimal selection via the AAC library's `IsCompact.exists_le_minimal`, attainment and the two directions of `criterion` |
| [LowerMark](lean/V88/LowerMark.lean) | `marked`, both directions with an arbitrary threshold and two factors |

The formal statements include $n=0$, a vacuous extra inequality because the bound is nonnegative. They quantify over commutative monoids and relations with the listed properties. The choice of tensor classes, the preorder laws, power padding, smaller supports, global compactness, crossing rigidity and applications to witnesses are hand arguments or cited results. See also the separate formal theorem [`Radial.minorant`](lean/V88/Minorant.lean) starting with a calibrated AAC functional.

## 2 · Controls

Run `python3 -B diagnostics/lower88.py` for 14,741 checks or `python3 -B diagnostics/lower88.py --large` for 500,933. The [exact script](../../diagnostics/lower88.py) enumerates a bounded part of the triple model of [§3](lowermarks.md). The larger run compares 285 supply minima, 81,225 pairs and 23,085 marked minima, with a further 8,125 charges in the delayed examples. It includes a test for treating separate maximizers as simultaneous.

The script separately constructs artificial high and low errors on the crossing, appends the remaining bits to reach all residues, and verifies the bounds and the half-crossing conversion in rational arithmetic. The larger run checks 311,073 padded entries, 77,104 half-crossing conversions and 36 cases too short for the chosen general precision inequality. These counts overlap. No discounted tensor supply is presumed or claimed.

## 3 · Handoff

1. Check the use of unbounded good lengths in [§1](lowerproof.md). The copy exponent stays fixed when raising the precision. The reduction must handle every large length, including residues.
2. Check that the ordinary sum law is obtained at the support's own binary label in §3 before using crossing rigidity, and that compactness only combines finitely many constraints at a time.
3. For the [marked test](lowermarks.md) stop at a modular choice. The further minimal descent in [the main statement](lower.md) has no mandate to retain a marked value.
4. Next compare the zero-real-error version with height-free modularity. The relation to the two-error version is the missing direction in [Eto v2, Remark 8.6(a)](https://hexagonmath.org/pdf/2612.04265v2#page=40).
