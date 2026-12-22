# V88 · Review plan for the one-number construction

[Main theorem](padding.md) · [Proof](paddingproof.md) · [Obstructions](paddingfield.md)

## 1 · What is mechanized?

The [separate comparison build](lean/README.md) includes six additional modules.

| Module | What is in Lean |
|---|---|
| [PricePolynomial](lean/V88/PricePolynomial.lean) | The weighted loss and product evaluation for any finite list of local power sums and integral multiplicities |
| [PrecisionRead](lean/V88/PrecisionRead.lean) | Uniqueness for a finite expansion with separated coefficients |
| [PricePrecision](lean/V88/PricePrecision.lean) | Separation of rational coefficients with individual bounded denominators and one-sample polynomial uniqueness |
| [PriceFactors](lean/V88/PriceFactors.lean) | Degree, coefficient bound and uniqueness of the positive factor multiset, including repetitions |
| [PriceDecode](lean/V88/PriceDecode.lean) | Clearing denominators by insertion, actual evaluation with local multiplicities, and uniqueness up to the displayed error for eligible records |
| [PriceDigits](lean/V88/PriceDigits.lean) | Elementary digit bounds, uniqueness in an integer base, and the three multiplicities plus the marker |

The number-field arithmetic, the identification with the two price conventions, the growth estimates, conversion from the rational fractions to finite digit strings, and the quartic field calculation are hand arguments. No upstream abc theorem is used here.

## 2 · Additional exact tests

Run `python3 -B diagnostics/padding88.py` for 198 checks or add `--all-pairs` for 2,390. [Source](../../diagnostics/padding88.py). The encoder evaluates the product in (19) exactly, thereby avoiding numerical calls to large logarithms. A deliberate rational perturbation of half the stated tolerance is added with either sign.

The decoder receives only the noisy number, degree bound, denominator bound and width. It successively finds the coefficients, then recovers the rational roots of the reciprocal polynomial. Scaling by the common coefficient denominator gives integer roots by the rational root theorem. For a monic polynomial with all real roots the coefficients of $P(x+t)$ are all nonnegative exactly when $t$ is at least the largest root. This permits integer bisection and exact synthetic division. The decoder next extracts the prime and digit locations. The diagnostic uses small primes and has an explicit upper cutoff in the trial division.

The larger run includes 301 coprime rational triples with sum through 44, four quartic tables (two conjugates with and without the chosen block) and the empty record. The rational data come from actual matrix diagonalization on the signed exterior array. In the field example the indicator is only at the ramified place above 3. Thirty order checks lift the two simple roots at 3 and 5 modulo the fourth power and evaluate the determinant factors. Local indices and residue degrees are from the hand field calculation. The longer run checks 306 decoded multisets containing 2,052 local entries with multiplicity, the thirty orders, and the two ambiguity comparisons.

These controls do not instantiate the very large identity matrices or certify any finite-precision implementation of an upstream price oracle.

## 3 · Handoff

Check the weights in (19), then the difference between clearing each denominator once and copying the corresponding matrix many times. Check separately that local ranks use minimum-order normalization when the input coordinates have common content. The [quartic example](paddingfield.md) is a useful control against treating the unmarked observation as a place-labelled one. The next issue is whether an **estimate** can be transported without decoding a numerical value first.
