# V88 · What can be kept fixed between the two arithmetic inputs?

**Reading guide.** The object to keep fixed is the value of every rational tensor at every placement. If a geometric extension to algebraic coefficients is already specified, see §3. These are comparison statements. They do not prove that the two existence proofs picked equal objects. All deductions in this note are by hand, with dependencies distinguished below. [The Lean interface proof](cold.md) has narrower hypotheses and conclusions.

## 1 · For a prescribed rational homogeneous flat

Take $H$ a homogeneous rational flat in [Eto v2, §§3 and 6][eto], equivalently a rational geometry of [Rodgers, Definition 3.1][r3]. Normalize the width to half the perimeter, logarithms to base $e$, values at zero as specified in each test, and take scalar invariance at the global place. See [retention §1](retention.md) for the exponential $R$. Subject to the cited theorems, the following properties of this **same $H$** are equivalent.

| Property | Link in the argument |
|---|---|
| It is the distinguished member of an AAC Liouville family in Eto's Definition 5.7, or satisfies the single-functional $\mathcal A_{\rm Alp}$ | [Eto, Theorems 5.8–5.9 and Proposition 6.1][alp]. This step uses his reading of the AAC extraction argument. In the singleton direction one just takes the family containing $H$ alone. |
| It satisfies the simultaneous $\ell_1$ congruence estimate $\mathcal A_1$ | [Signed extraction](extraction.md) converts this to the simultaneous Frobenius estimate via [Rodgers's binary extraction theorem][r1] and [his signed method][r6]. For the converse use $\|X\|_2\le\|X\|_1$. |
| It satisfies the Frobenius estimate at a single prescribed prime, or $2^\delta\le1+3u$ there, or the positive lower bound at every fixed relative gap | [Rodgers Theorem 2.2][r2]. Our [finite calculation](retention.md) gives $z^\delta\le1+zu$ for every $z>1$ from the congruence estimate. A single prime even suffices for the $\ell_1$ hypothesis by [extraction §§2–4](extraction.md). |
| Its rational local residuals have nonnegative sum | [Rodgers (2.3) and Theorem 2.2][r2]. This includes an optimized error at infinity. |
| It admits a simultaneous adelic comparison of [Rodgers Definition 3.2][r3] | [Rodgers Theorem 3.3][r3]. This includes compatible probability laws over all number fields. In the reverse direction his theorem uses just one totally imaginary extension with one positive price. |
| There is an extension with [OpenAI ERH (4.3)–(4.4)][erh] | From the previous row, discard the extra structure, bound the infinite-place values by their size bound, then dominate the finite expectations by the pointwise suprema. [Reverse §§2–5](reverse.md) proves necessity from the weaker comparison itself. For necessity the rational field alone is enough. |

For the first row one can also go directly from a Liouville family satisfying the displayed input of [Rodgers Proposition 6.2][r6] to [his Theorem 7.1][r7]. His proof already keeps the specified distinguished rational input. In particular his paper already addresses the existence of one common witness. The point of examining arbitrary singletons is the quantifier over individual witnesses. The forward direction in the second row addresses the issue raised just after [Eto Proposition 6.1][open], conditional on geometric extraction. It is not a consequence of replacing the Frobenius norm by its square.

There is also a one-way consequence **without homogeneity**. At a fixed placement, the prime-2 $\ell_1$ power test implies monotonicity under the bounded-height two-error preorder there, by [the two integer arrays](carries.md). Hence (A1) implies (Mod) of Eto §8.2 for flats. On the square it implies the (Err) conclusion with a bounded loss, by [carries §3](carries.md) and Eto's exact result. These implications do not decide if every geometric functional satisfies the arithmetic estimates or if every modular flat does.

## 2 · Two AAC interfaces

[Eto][eto] uses the December development of Alpöge, Anonymous and Claude. [Rodgers R1][r1] is a mathematical reconstruction. The [uploaded guide and the joint Lean replay](../v87/sources.md) instead use the Sernau and Claude edition pinned at `6b1a33c`. A name such as “Liouville” alone is not an identification of their hypotheses.

For the latter edition take a curved homogeneous geodesic functional over $\mathcal O_K$ satisfying the actual AAC Liouville property in [arithmetic §1](arithmetic.md). Use [ColdPrice](cold.md) to calibrate it on the whole plane. [Arithmetic (2)](arithmetic.md) gives the finite-place supremum comparison with the $\ell_1$ archimedean term for all $\lambda>0$. This last argument and [the local identification](finite.md) are hand work. Now [reverse §2](reverse.md) gives $\mathcal A_1$ on rational tensors using the places over each rational prime. Thus the table applies to its rational values. With these dependencies one can use the stronger Frobenius conclusion without assuming that this particular witness was minimal. This is a different proof from [the modified squared mass argument](square.md), which uses minimality and additionally retains a copy estimate.

The exported Lean type in [Cold](lean/V88/Cold.lean) alone asserts geometry. The $\ell_1$ proof is where arithmetic enters. No assertion here makes a mere geometric witness Liouville.

## 3 · Number fields and individual choices

A prescribed geometric value on a number field can be extended to the algebraic closure using the construction of [Rodgers Proposition 4.3][r4] with the starting field in place of $\mathbb Q$. In its finite-field-extension step use a basis over that starting field. Products use its structure constants, rescaling nonzero coefficients remains free, and power regularization removes the fixed factor from taking coordinate sums. Finite lists glue by using a common finite extension. Alternatively, the same method for a prescribed ground-field functional appears in OpenAI's scalar-extension results discussed there. No multiplicative local valuation is being extended by that argument.

When the starting field is a number field, any such extension restricts to the original rational geometry. In [Rodgers Theorem 4.6][r4] the hypothesis is **any** extension from Proposition 4.3. [His §5][r5] fixes that $h$ for selection. Thus subject to those results the original geometric values over the starting field can be retained too. Proposition 4.5 leaves a possible common Galois substitution between different extensions. A substitution acting on coefficients is different from equality on each array. Nothing here compares two different prescribed rational geometries.

The fact that the comparisons can be supported by this one $H$ does not identify their individual local functions. A pointwise supremum $B_v$ need not be product-additive. Even an additive functional achieving the supremum at a given tensor need not do so at another. [Rodgers R1, Definition 5.19][price] distinguishes the infimum over decompositions, its power regularization and its stabilization by equality tensors. The correction $-\operatorname{ord}_p$ is $\lambda\log|\cdot|_p$ at $\lambda=1/\log p$. The fixed-positions stabilization and a price required to work on the entire plane are separate objects until a proof identifies them.

## 4 · What was already known about the preorders

* [Eto v2, Theorem 4.3 and Corollary 4.5][order] compare the unrestricted growth version and the two-error relation on integral tensors. His multiplier test is modulo the integer lattice with real multipliers and sign maps. His rational variants have their own hypotheses about the supply. His theorem does not impose a common polynomial threshold as the required precision grows.
* [Eto Appendix B.2][b2] cites [David Gehring at `b3e64ab`][gehring]. [The proof][proof] treats rational tensors on the same set of at least two sites, with possibly different alphabets, in the blocked setting over a fixed totally imaginary field. It batches whole seeds of each size, uses OpenAI's ordered power construction and rounds the final scalar. The result gives one partition shared by all terms, integer site matrices and bounded-height dyadic coefficients after clearing. The formal reverse implication in [Result.lean][result] concerns the strengthened witnesses. For unrestricted blocked witnesses the reverse is the projection onto the coefficient of 1 in an integral basis from the OpenAI manuscript. It uses control at every infinite place. We have read the code and proof, without independently replaying Gehring's project.
* The above already covers the rational modular-to-blocked implication. Compare our [small-form argument](modular.md) and [blocking argument](blocks.md) for a different formulation involving the field's own integral arrays. No result for arbitrary algebraic coefficients follows just from applying a rational theorem to each coordinate. Both errors remain. Exact asymptotic restriction is a separate question.

## 5 · Source record and handoff

The [Eto PDF][eto] used here is *The Integers We Thought We Knew*, Tokuhiro Eto, v2, SHA-256 `5026f0255d5f895921b948e96976dcf8db4fa49cdbc2a76fea0be31064ed8c7b`. For Jeremy Rodgers, *An Arithmetic System of Measured Subspaces* ([DOI](https://doi.org/10.5281/zenodo.25220760)) and *A Fixed-Prime Criterion for Adelic Tensor Comparison* ([DOI](https://doi.org/10.5281/zenodo.25228539)), links below point to the author's reading editions pinned at `361fa63`. The latter is Eto's [R2]. Some formulas in these transcriptions are imperfect. We checked the superscript in Eto's (7) on the typeset page. The source references supply hypotheses and proof dependencies, without a claim of priority or an audit of every cited argument.

Review the two different widths used in [extraction §4](extraction.md), the order in which the modulus and power are fixed in [carries](carries.md), and the approximation of all infinite places in [reverse §4](reverse.md). The most direct remaining comparisons concern the stabilized local price and whether geometric or modular conditions alone can furnish a uniform arithmetic gap.

[eto]: https://hexagonmath.org/pdf/2612.04265v2
[open]: https://hexagonmath.org/pdf/2612.04265v2#page=28
[alp]: https://hexagonmath.org/pdf/2612.04265v2#page=23
[order]: https://hexagonmath.org/pdf/2612.04265v2#page=16
[b2]: https://hexagonmath.org/pdf/2612.04265v2#page=51
[r1]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/measured-subspaces/section-5-8.md
[price]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/measured-subspaces/section-5-6.md
[r2]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-2.md
[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md
[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md
[r5]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-5.md
[r6]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-6.md
[r7]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-7.md
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=29
[gehring]: https://github.com/skippyssk/BlockedTensorComparison/tree/b3e64abf7861aba99c874272d8ba5de159ac6eaa
[proof]: https://github.com/skippyssk/BlockedTensorComparison/blob/b3e64abf7861aba99c874272d8ba5de159ac6eaa/Proof.md
[result]: https://github.com/skippyssk/BlockedTensorComparison/blob/b3e64abf7861aba99c874272d8ba5de159ac6eaa/Result.lean
