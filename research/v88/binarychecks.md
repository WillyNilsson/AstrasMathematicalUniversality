# V88 · Checks for the binary summands

[The fixed-place statement](binaryread.md) · [Constrained families](binaryfamily.md) · [Increasing sets of primes](allprimes.md) · [Reproduction](lean/README.md)

## 1 · What is in Lean

| Module | Checked part |
|---|---|
| [BinaryGain](lean/V88/BinaryGain.lean) | The three-branch inequality (40), including the exact exponential coefficient condition. |
| [BinarySlope](lean/V88/BinarySlope.lean) | Supporting lines of the scalar response using the earlier strict tangent calculation. |
| [BinaryScale](lean/V88/BinaryScale.lean) | Both one-sided bounds of (41) at a finite index. |
| [BinaryLimit](lean/V88/BinaryLimit.lean) | Natural ceiling choice, rounding and convergence of the lower factor to one for fixed budget and growing widths, assuming eventual room for the rounded coefficient. |
| [BinaryControl](lean/V88/BinaryControl.lean) | A bound by each fixed penalty before integrating against a moving law. |
| [BinaryCompact](lean/V88/BinaryCompact.lean) | On a compact set, with fixed continuous objective $f$, increasing continuous nonnegative deficits $d_j$ and the uniform penalty hypotheses, feasibility of a given bound at arbitrarily late stages is equivalent to one point with all deficits zero and $f$ within the bound. |

The compact criterion uses $f+j d_j$ with fixed $f$. In [the growing-prime argument](allprimes.md) the corresponding objective is $f_j$ and also increases. That extension, the weighted aggregation, the tensor and arithmetic realization and the source-specific hypotheses are separate hand steps. In particular no claim of formal verification of (43) or (48) is made.

## 2 · Reproducible checks and a counterexample

Run `python3 -B diagnostics/binaryread88.py` (1,046 controls) or append `--all-pairs` (5,888). [The script](../../diagnostics/binaryread88.py) uses rational arithmetic for the 3,240 extended checks of (40) in exponential units. The condition $M\ge nA$ cannot simply be dropped. With $A=M=1$, $x_1=x_2=9/10$ and $n=4$, one gets $2.8>2+0.9^8$.

The remaining analytic controls use 70 decimal digits with one-sided absolute tolerance $10^{-45}$. There are 1,080 checks of the local expressions and 1,524 prime terms in the aggregate checks. For the latter use $T=\operatorname{diag}(1,12)$ at separation $1/2$ and rate one over the rationals. The inputs are priced by the forced two-site Smith values and the normalized sum law, **not** by a solver for an unpinned optimization. Fourteen comparisons check the intercept and fixed prime support on doubled scales from 4 through 512. Twenty-eight checks verify the aggregate error bounds. A discrete two-choice control distinguishes coupled and independent minimization. None of the synthetic local samples is asserted to define a whole-plane price.

## 3 · Handoff

Check the roles of the radius, power penalty and attenuation. The parameter $n$ in (40) remains $n$ when the radius is $n^3$ in (46). The per-place rounding cost is allowed to grow, but its sum divided by the width must tend to zero. A natural next question is how much information about the possible joint laws is retained by the intercept on all inputs.
