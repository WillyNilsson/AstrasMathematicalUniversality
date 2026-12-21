# V88 · Review guide for one-price approximation

[Main theorem](individual.md) · [Lean runner](lean/README.md) · [Finite controls](../../diagnostics/ports88.py)

## 1 · What is in Lean

* [Radial.minorant](lean/V88/Minorant.lean) starts at an actual curved AAC geodesic functional over $\mathcal O_K$. It chooses a minimum below it, with the same norm, homogeneity, `ObeysLiouville` and `UnpinnedTests`. The OpenAI `ColdPrice` from this minimum is bounded by the initial field price on all layouts over $K$, simultaneously. Homogeneity of the starting functional is unnecessary.
* [Ports.rev_input and join_unique](lean/V88/SplitDigits.lean) use one common reversal at every split of a digit string. [Ports.earlier and unique](lean/V88/Schedule.lean) check the strict projection inequality and unique evaluation for dependencies through earlier levels.
* [Ports.balance](lean/V88/PortFlux.lean) proves cancellation of the check contributions in opposite directions from the common incoming capacity. It is an identity of sums before angular integration.
* [Ports.orthogonal](lean/V88/PortSigns.lean) treats an independent sign for every port-symbol pair. [Ports.mass](lean/V88/PortRMS.lean) proves the resulting exact sum of squares for a fixed exterior coordinate, given that its internal assignments give distinct port tuples. It uses real coefficients, so it applies separately to real and imaginary parts. For different alphabets, embed them into one finite alphabet at all ports, ignoring extra signs.

These are partial proofs. The array translation and residual step in [boundaryprice](boundaryprice.md), group and box realizations and decoding inequality in [dualgrid](dualgrid.md), and the rest of the [two-error](tilebound.md) and [correlation](cosine.md) arguments are hand proofs. In particular no numerical computation below evaluates an unknown modular price.

## 2 · Reproducible finite controls

Run `python3 -B diagnostics/ports88.py --all-pairs` at the repository root. Standard library only, seed 88033 and exact integer tests. The full run has 5,290 cases.

| Cases | What is tested |
|---:|---|
| 1,162 | Generator lists for seven finite abelian groups. Each code and its annihilator are enumerated and tested for every coordinate order. Each earlier prefix gives fixed low digits and all high digits. |
| 31 | Brute force over tile words and check completions on boxes of side two. There are 30 two-dimensional boxes and one three-dimensional binary box with parity code. All 8,973 exterior words across the boxes have unique interiors. For the very same exterior set, each order gives a bijection onto all incoming words. |
| 4,096 | Every binary sign and shift choice on four ports joining two small arrays. Average squared contraction agrees exactly with the product of squared norms divided by four. |
| 1 | At a four-letter split keeping one high digit each, using the identity in place of reversal reads the same bit twice. |

The default suite uses 4,305 cases. The negative control concerns this decoding rule only. A different construction might still work. In the two-letter case reversal of one digit changes nothing.

## 3 · Handoff

Review the two arithmetic rows with opposite signs in the errors and the use of the ideal sum in the first. The log-price width may grow, but it is sublinear in the number of tiles. The estimate applies separately to each full boundary, with the auxiliary power limit taken first. The ideal boundary changes with the masks, so its lower bound must hold for **every** realization. Both a tile and a check can receive digits on the very same port. The schedule uses the low digits determined before accepting the high ones.

For [cosine](cosine.md) check the single-place scalar change, the character field and the order of quantifiers in the complex specialization. The same geometry is chosen before the tests. In the number-field result the original modular price may be larger than its arithmetic minorant. Keeping its values in these conclusions does not transfer all of the minorant's inequalities to it.
