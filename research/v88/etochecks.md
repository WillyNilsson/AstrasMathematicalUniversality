# Pair-sum checks and review handoff

[Statement and powers](eto.md) · [Binary precision](etobinary.md) · [Joint replay instructions](lean/README.md)

## 1 · What is formal

Seven modules in the pinned Lean 4.36 track. These are separate from the main Astra declaration count. The two registry entries stay partial.

| File in namespace `V88.Pairing` | Scope |
|---|---|
| [PairSlice](lean/V88/PairSlice.lean) | `split` expands the contraction, `rank_two` factors through two columns, `single` compares to an integral matrix reducing to the identity over a nonzero ring. |
| [PairLift](lean/V88/PairLift.lean) | `through` chooses a unit coordinate over any valuation subring and finds the full-rank partner. |
| [PairCover](lean/V88/PairCover.lean) | `cover` proves the three-site obstruction by the kernel of a rectangular matrix. |
| [PairTensor](lean/V88/PairTensor.lean) | `tradeoff` takes the two-block display for $U$ in §3 of [the proof](eto.md) as input, with alphabet a disjoint sum and unrestricted other matrices. |
| [PairBinary](lean/V88/PairBinary.lean) | `square_roots` proves the two determinant products and the polarized identity. |
| [PairDepth](lean/V88/PairDepth.lean) | `precision` proves the necessary error bound for arbitrary multiplicative valuations and arbitrary four binary matrices. |
| [PairSwap](lean/V88/PairSwap.lean) | `attained` checks explicit permutations entrywise. `exact_threshold` gives the equivalence allowing arbitrary matrices. |

The translation from the named four-site tensors into these coordinate displays, the power specialization, membership of permutation matrices in the invertible group, the composite-modulus inference and orbit-closure interpretation are hand arguments. No import of a modular flat or global arithmetic comparison is needed.

## 2 · Reproducible controls

[Python source](../../diagnostics/eto88.py), exact arithmetic, seed 880257. Run `python3 -B diagnostics/eto88.py` for 493 cases or add `--all-pairs` for 3,430. The larger run compares 96 rational rectangular contractions to the two outer products, checks 1,024 binary determinant identities, all 16 swapped entries, 2,274 mixed slice entries and five full ranks for $2\le q\le6$, and 15 constrained two-copy ranks. These last cases distinguish a false uniform rank bound from the existence of a suitable input direction. No inference depends on random sampling.

## 3 · Handoff

Review the order of the four sites and the sign of the mixed term, then the fact that the direction chosen by the kernel argument may depend on the first local matrix. Eto v2 PDF as checked has SHA-256 `5026f0255d5f895921b948e96976dcf8db4fa49cdbc2a76fea0be31064ed8c7b`. Compare Remark 7.14 and the last paragraph of Remark C.16. The exact question here has one summand and no small real error. Next ask whether joint binary maps can increase the precision. An invariant involving two invertible flattenings should be compared only after accounting for its normalization under all four local maps.
