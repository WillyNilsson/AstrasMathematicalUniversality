# V88 · The cost of losing a basis modulo a prime

**Status.** Hand theorem for review, with [separate Lean results and checks](valuationchecks.md). A common function gives two pressures and can be read by a third construction. The comparison fixes a single local witness throughout. The result here concerns specified linear systems. There is no claim of uniqueness of the witness on arbitrary arrays.

## The question

If a list of independent measurements becomes dependent modulo a prime, must we discard them as a set? Discarding them misses the price of regaining independence. At the other extreme, counting them as fully independent misses the same price. For example, $x+y$ and $x+(1+p^a)y$ span the plane over the rationals. Recovering two coordinates from them involves division by $p^a$. At scale $\lambda$ the missing cost is $a\lambda\log p$. This example varies the exponent in [OpenAI SAC Example 11.12][sac].

## The result

Fix a number field $K$, a finite place $v$, $|p|_v=1/p$ for $v\mid p$, and $\lambda>0$. Write $\alpha(c)=-\lambda\log|c|_v$, with $\alpha(0)=+\infty$. Let $P$ be **any one** whole-plane price [before domination](localorbit.md#1--local-extension-before-imposing-a-global-majorant). This means scalar value $-\alpha$, additivity on products, monotonicity for integral maps at each point, the usual grouping conventions, and the half-perimeter direct sums, including the maximum at zero width. The value is finite exactly off zero. In particular this covers a calibrated AAC local functional with these rules by [restriction to the field](finite.md). No Liouville bound, minimality, averaging or prescribed geometric majorant is used.

Give a spanning list $v_i\in K^r$ positions $x_i\in\mathbb R^2$ and real scores $t_i$. Drop zero vectors. Keep the coordinate frame fixed. For momentum $z\in\mathbb R^2$ set
$$
 C_i(z)=t_i+x_i\cdot z,\qquad
 f_B(z)=\sum_{i\in B} C_i(z)-\alpha(\det B),\qquad f(z)=\max_{B\text{ basis}} f_B(z).
 \tag{1}
$$
Every determinant is taken **in the field**. Replacing $v_i$ by $\gamma v_i$ and $t_i$ by $t_i+\alpha(\gamma)$ has no effect. Every measure below uses the same $z$ for all inputs.

| Construction | Value | Reason |
|---|---|---|
| Scored exterior sectors, natural determinant normalization | $\mathbb E f(Z)$ for isotropic $Z$ with logistic projections | [Exterior proof and finite error](localwedge.md) |
| Symmetric coefficients, writing the other forms in a basis $B$ of rows | $\int (f-f_B)\,d\nu$ for the Bose measure on the punctured plane, allowing $+\infty$ | [Power proof and exact finiteness domain](localpowers.md) |
| Rescaled polynomial contexts, calibrated at $b\lambda_b=\lambda$ | Can recover $f(z)-f_B(z)$ at any chosen $z$ from an integral matrix | [Windows and polynomial implementation](tentprice.md) |

The first two pressures determine one another via [a series of dyadic dilations](bothstatistics.md), using the known frame value and one finite chart or a specified limiting prescription. In particular **any two individual local prices with this calibration agree on both optimized limits**, even if they come from different global comparisons. No selection of a common optimizer is needed. A finite sector at fixed length is a different question.

## Relation to the sources

* [OpenAI, *Arithmetic tensor geometry*, Appendix B][atg] computes the first formula for ordinary spectral systems, i.e. with no determinant penalty. We retain its signed sectors and its finite error. [OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, §§7.1–7.5][erh] computes the second for ordinary systems and treats integral coefficients at a finite place when reduction preserves the bases, with strict intercepts.
* [OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry*, Definition 11.10 and Proposition 11.11][sac] already introduces the determinant penalty for a rescaled window and uses Cramer's rule. The question here is whether the same calculation is forced **already at the original fixed price** for the other two constructions. The [pivot lemma](pricedbasis.md), the local versions of extrusion, and the endpoint argument supply this passage. The scalar extraction from the windows is a consequence of that paper, not a derivation of its sensor theorem.
* With trivial valuation the ordinary formulas apply, using the homogeneous bounding geometries for nonhomogeneous prices. There is then no nonzero order to recover. The finite-place sensor comparison uses a genuine prime. Nothing here identifies an unconstrained AAC minorant with a pinned geometric price. See [the distinction between those classes](minorants.md).

The important input from the older definitions is uniform control of **integral** changes of variables on the whole plane, together with the exact direct sums. Hence losing rank in the residue field and losing rank over $K$ have quantitatively different consequences. The open question of which geometries have an admissible global comparison remains.

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=97
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=45
[sac]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=111
