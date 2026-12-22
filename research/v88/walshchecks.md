# Signed relabellings · replay and handoff

[Statement](walsh.md) · [Construction](walshproof.md) · [Coefficient cost](walshcost.md) · [Joint Lean track](lean/README.md)

## 1 · What is formal

Ten modules in the pinned Lean 4.36 track. Most importantly, `V88.Relabel.exact_relabel` and `V88.Relabel.four_budget` give the four-index conclusions in paired-bit coordinates.

| Modules | Checked mathematics |
|---|---|
| [WalshPlane](lean/V88/WalshPlane.lean), [WalshMove](lean/V88/WalshMove.lean), [WalshSum](lean/V88/WalshSum.lean) | Quadratic zero set, distinct rows of each character matrix, sum over all nontrivial characters. |
| [WalshFour](lean/V88/WalshFour.lean), [WalshWord](lean/V88/WalshWord.lean) | Two binary shears, order-four identity and product over the $r$ pairs. |
| [WalshUpper](lean/V88/WalshUpper.lean) | Additive coordinates in the finite field plane and the sum of exactly $2^{r+1}-1$ signed terms at every $r>0$. |
| [WalshMass](lean/V88/WalshMass.lean), [WalshBound](lean/V88/WalshBound.lean), [WalshPrice](lean/V88/WalshPrice.lean) | Orthogonality, Cauchy–Schwarz, total product bound and scalar elimination of the congruence term under both errors. |
| [WalshArray](lean/V88/WalshArray.lean) | The actual four indices, sign magnitudes, and the lower bound with four independently chosen permutations. |

The complex character table is auxiliary. Every weight used for the upper bound is proven to square to one. The final equality is over the reals with weights of absolute value one. It gives the same integer arrays since all factors are signs or zeros. Reading output labels backwards as a direct-sum restriction, the conversion to Eto's shared-zero convention, the diagonal baseline, asymptotic statements and the odd-power case are hand arguments. No claim about the full rate with arbitrary local maps.

## 2 · Actual maps and checks

Run `python3 -B diagnostics/walsh88.py --maps 1` for the three labels in the original shared-zero convention, or replace 1 with $r=2,3,4,5$ for $n=2r$. Output is JSON. For each label, the four records are in order $a,a',b,b'$. At output letter $i$, read the input letter `source[i]` and multiply by `weight[i]`. The fixed complement translating the two conventions is included. Each input record is a signed permutation. The two vertical permutations remain fixed throughout.

The [script](../../diagnostics/walsh88.py) uses a polynomial basis, ordinary integers and parity. It checks the entire finite multiplication table on nonzero rows before forming the quadratic correction. It uses no numerical tolerances. The signed construction is deterministic. The extra cost checks use seed 880259. Run without arguments for 4,697 cases or with `--all-pairs` for 1,184,691. The large run covers 1,118,480 matrix entries for $r=1,\ldots,5$, 119 permutations, 65,792 four-index entries directly in Eto's convention at $r=1,2$ and 300 independent weighted mass checks. These are counts of controls, with no inference of statistical independence.

## 3 · Handoff

Check the labels at which the two ends of a given wire must agree, the order in which the source permutations are read, and the coefficient bound in the presence of the real error. Compare [Eto v2, Remark C.16](https://hexagonmath.org/pdf/2612.04265v2#page=62) with the distinct single-image definition in Proposition C.13. The PDF digest is recorded with [the first orbit test](etochecks.md). Next distinguish a label count obstruction from a bound on total amplification when dyadic weights can be arbitrarily large subject to a linear height bound.
