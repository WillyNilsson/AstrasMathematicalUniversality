# V88 · Controls and handoff for field ascent

[Statement](ascent.md) · [Proof](ascentproof.md) · [Short rows](ascentrows.md)

## 1 · Failure at equal precision

Here are three-entry tests of the algebra in (11)–(12), independent of any claim about prices. Work over the Gaussian integers. Take $m\ge2$,
$$
 D=(1,1,0),\qquad u(m)=(1,im,-m^2).
$$
A row of house below $m$ killing $u(m)$ is zero. Reduce successively modulo $m$, since every nonzero Gaussian multiple of $m$ has magnitude at least $m$. The conjugate satisfies the same property.

Yet the product $u(m)\otimes\overline{u(m)}$ has the sum of entries $(0,2)$ and $(1,1)$ equal to zero. This two-entry row has reading one on $D\otimes D$. The obstruction persists for arbitrarily large $m$. Thus an independent short-row implication for each factor does not in general persist for their product at the same precision.

Replace the second vector by $\overline{u(m^3)}$. Each of the powers from zero through eight of $m$ now occurs once, multiplied by a unit. The same reduction proves injectivity against rows of bound strictly below $m$. A plain trace still loses the $(0,1)$ entry, where the target is one. The two traces against $1,i$ together retain the implication. A large enough integral linear combination does too, as in [the proof](ascentproof.md) §3.

Run `python3 -B diagnostics/ascent88.py` for 24,550 checks or add `--large` for 2,234,413. The [exact script](../../diagnostics/ascent88.py) uses pairs of integers for complex arithmetic. The larger run includes all 1,972,808 rational integer rows in two boxes on nine entries, 260,280 single-factor digit tests, 18 equal-precision obstructions and 1,305 checks of the common discount for cyclic permutations. These are controls on the calculation. No geometric counterexample is asserted.

## 2 · Formal scope

In the [separate Lean 4.36 track](lean/README.md), namespace `V88.Ascent`.

| Files | Result |
|---|---|
| [AscentLine](lean/V88/AscentLine.lean), [AscentRat](lean/V88/AscentRat.lean) | The line subgroup, a real coefficient in $[0,1)$ and the bounded rational alternative `odd_or_half` from the pinned effective Kronecker theorem |
| [AscentDigits](lean/V88/AscentDigits.lean) | Signed integer readings in a common base, `odd_or_list` |
| [AscentRow](lean/V88/AscentRow.lean), [AscentStep](lean/V88/AscentStep.lean), [AscentStages](lean/V88/AscentStages.lean) | Contraction, one replacement, an arbitrary finite family and the eventual quantifiers in `staged` |
| [AscentPrices](lean/V88/AscentPrices.lean) | `simultaneous` supplies one family with the row implication and the total discount at every group element |
| [AscentTrace](lean/V88/AscentTrace.lean), [AscentBase](lean/V88/AscentBase.lean) | Nondegenerate trace list over a number field and the reduction to integer coordinates on the rationals |
| [AscentIdeal](lean/V88/AscentIdeal.lean) | `ideal` converts a house gap for an ideal and a small error into the short-row implication after scalar clearing |
| [AscentTogether](lean/V88/AscentTogether.lean) | `together` combines the staged choices, simultaneous abstract price bounds, trace list and rational approximation at every sufficiently large length |

The last theorem assumes a source of individual factors at every requested exponential row bound, with heights allowed to depend on that request. It takes the price readings as data and states the size requirement on the integer base explicitly. Specializing to the Galois action, verifying the base is only exponential, producing the factors from the grid, geometry, ordinary field extension, the ideal norm bound, the compact selection application and the consequences for witnesses are hand arguments or cited results.

## 3 · Review priorities

1. Check that the fixed discount in (11) survives an arbitrary increase in $m$. Heights may change with $m$. Taking large lengths first for each fixed $m$ is essential.
2. Check both orders of choices. The slot discounts need not line up under conjugation. Each **common** conjugation retains one, and later factors have to tolerate all earlier heights.
3. Check that (13) prices a trace of a single product. The coefficients in its trace representation may be large since the absolute value of a nonzero scalar for this global price is trivial.
4. Distinguish the two conclusions of [§2](ascent.md). Can a specified lower choice be extended under a specified upper one if they differ on ground tensors? Can the short odd reading be made exactly one over a number field?
