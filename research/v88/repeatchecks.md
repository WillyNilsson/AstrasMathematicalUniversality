# V88 · Polynomial test handoff

[Statement](repeat.md) · [Proof](repeatproof.md) · [Consequences](repeatobserve.md)

## 1 · What is formal

The [separate joint track](lean/README.md) contains the finite construction in the namespace `V88.Repeat`.

| Files | Content |
|---|---|
| [SameBits](lean/V88/SameBits.lean), [SameDigit](lean/V88/SameDigit.lean) | Binary weight count and signed extraction at a chosen exponent |
| [SameExpand](lean/V88/SameExpand.lean), [SameSymm](lean/V88/SameSymm.lean), [SameNorm](lean/V88/SameNorm.lean) | Expansion with repeated choices, reindexing at distinct choices, symmetrized row and mass |
| [SamePull](lean/V88/SamePull.lean), [SamePrefix](lean/V88/SamePrefix.lean) | Cost of a contracted row and last-to-first replacement |
| [SameLower](lean/V88/SameLower.lean), [SameAffine](lean/V88/SameAffine.lean) | Degree padding, scalar and separation of homogeneous parts |
| [SameOutput](lean/V88/SameOutput.lean), [SameSize](lean/V88/SameSize.lean) | Explicit construction and height |
| [SameSchedule](lean/V88/SameSchedule.lean), [SameResult](lean/V88/SameResult.lean) | Exact bit schedule and `simultaneous` |

The specialization to ordinary polynomials, choice of stages from (22), geometric discount, limits, and applications (37)–(38) are hand proofs. They depend on the earlier [grid](quadgridchecks.md), [unit row](unitrowchecks.md) and [geometric comparison](lowerchecks.md) as indicated in the text. No priority claim or general solution is intended.

## 2 · Diagnostics

Run `python3 -B diagnostics/repeat88.py --large`. The test visits 478,192 multisets of binary weights, 627 budget schedules, 35,207 short rows and 17 examples of quadratic failure. It checks 59,830 signed lists of monomials on the actual staged output for degrees two and three, including 51 vanishing lists with distinct terms. Counts include repeated representations and the vanishing count overlaps. It separately checks 36 full expansions. All arithmetic is integral.

## 3 · Handoff

Check the exponent $2^k-1$ before specializing to a symmetric product, the cost of the scalar separating degrees, and the order of quantifiers in (38). The individual observer or the family defining a supremum is fixed first. A natural next target is a fixed family of algebraic equations that detects a discount on the growing input format, or a proof that detecting it must consume more degree or height. The fact that every one of the sublevels is closed gives a finite system at each format. It leaves the growth of these systems open.
