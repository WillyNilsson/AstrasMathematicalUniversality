# V88 · Checks for the matched order test

[Two questions](stable.md) · [Arithmetic construction](stableproof.md) · [Replay instructions](lean/README.md)

## 1 · What is in Lean

| Module | Result |
|---|---|
| [GateRatio](lean/V88/GateRatio.lean) | Two separated limits with positive scale and nonnegative lower endpoint give one integer grid threshold and a strict reversal for all sufficiently late samples. A path from yes to no has a first loss. |
| [GateBound](lean/V88/GateBound.lean) | The soft sum bound, one-sided errors, exponential decay and convergence used in (30). |
| [GateLocal](lean/V88/GateLocal.lean) | On a commutative monoid, exact powers, projection lower bound, subadditivity and two record limits give the equivalence (31). |
| [GateWires](lean/V88/GateWires.lean) | With the anchor limit and the pinned shift rule as inputs, stability for the two sequences of binary factors is equivalent to equality with the limit. Stability under all factors is equivalent to additivity. |
| [GateChoose](lean/V88/GateChoose.lean) | For a compact representing family with continuous evaluations, stability under all multipliers is equivalent to simultaneous maximization. Also the half-gap inequality. |

The intended monoid is that of tensors primitive at the specified place, up to mutual integral local maps, index permutations within a point and dummy indices. In the proof one may choose representatives to form the two records. If one uses a quotient for the monoid, make those choices once per class. Additivity or a gap is evaluated on classes. The construction of the two record maps in this specific model, verification of all source hypotheses and the two-axis rigidity argument are hand steps. In particular `wire_iff` does not assume or establish a limit when no whole-plane price exists. In the hand proof the stability hypothesis first gives existence via the wire equalities.

## 2 · Two independent types of control

[Run the diagnostic](../../diagnostics/gate88.py) with `python3 -B diagnostics/gate88.py` (2,504 controls) or append `--all-pairs` (14,130). The extended run includes the following.

* Actual matrices give 360 price and error tests, 12,960 comparisons with a common tensor factor and 162 constructions of the matched pair, including a check at other primes. The matrices are $\operatorname{diag}(1,p^s)$ for $p=2,3,5,7$, $0\le s\le8$ and $0\le t\le9$. Use $\lambda=1$ and separation $1/2$. Group the additional row leg at the first site. This gives the two power sums $1+p^{-2\min(s,t)}$ and $1+p^{-2t}$ by local elimination. Integer or rational arithmetic decides the order. The log error bound allows $10^{-14}$ absolute tolerance.
* For 648 tests on a **free commutative monoid**, give two additive log observations respective exponential values $(2^a,1)$ at one generator and $(1,2^b)$ at another. Their maximum has log defect $\min(a,b)$ in base two. A scalar perturbation $2^{-4-d}$ is added to each exponential value of the signal and reference. Integer powers and an integer threshold give a yes-to-no path. A common factor valued equally by the two observations gives no reversal. The test also checks the loss of at least half the gap for mixtures at all multiples of $1/12$. All those calculations are exact.

The second model tests the logical distinction. It supplies **no** example of an actual geometric price with a reversal, and is not included among the actual matrix tests.

## 3 · Handoff

Check that it is the entire tensor product of the two records with the common multiplier that is evaluated. A product of separately optimized answers would erase precisely the phenomenon in question. Next look for structural constraints on the unpinned decomposition bound that force stability, or a genuine higher-order tensor whose tight costs witness a reversal. The comparison of a prescribed law with a varying optimizer needs a distinct test.
