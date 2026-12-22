# V88 · Which local prices have to agree on a code?

**Status.** Hand theorem for review, with a [conditional Lean implication](lean/V88/LiftCaps.lean). Assume a complete comparison as in [Rodgers R2 Definition 3.2][r3], using the four clauses of [OpenAI ADL Theorem A.1][adl]. No minimality or uniqueness of the homogeneous geometry is assumed. The construction below uses the [two-way digit argument](dualgrid.md), the [OpenAI Gaussian cut formula][atg], short decompositions and selection. There is no binary extraction hypothesis in the implication starting from a complete comparison.

[Proof of the estimate](codeproduct.md) · [Choosing the improved law](codechoice.md) · [Tests and limits](capchecks.md)

## 1 · Result

Fix the number field $K$, the homogeneous planar price $h$, the positive rate $\lambda$ and the whole family of probability laws $\mu_v$ in the comparison. At an infinite place $z$ we can **replace just $\mu_z$** so that all of the following hold.

* The new family is still a full comparison for the same $K,h,\lambda$. Every finite-place law and every other infinite-place law is unchanged.
* The expected price **at $z$** is at least its old value on **every** nonzero local input simultaneously, with arbitrary sites and arbitrary extra legs.
* For every unsigned abelian subgroup code $C$, every price in the support of the new law takes the value
$$
 P_z(Y_C)=w(C)+\frac{\lambda}{2}\log|C|.
\tag{1}
$$
This is its individual upper bound. Here $Y_C=\sum_{x\in C}\bigotimes_j e_{x_j}$. The positions are implicit. The number $w(C)$ can be computed without any price by [directional projection gains](individual.md) or by integrating the logs of the cut ranks as in [ATG Appendix A][atg]. A code can include independent labels on overlapping supports. More general subgroups allow, for instance, a record of two unconstrained symbols together with their sum and other group homomorphisms of the pair.

At a finite place **every original sample on the support already gives**
$$
 P_v(Y_C)=w(C).
\tag{2}
$$
Thus the conclusions can be enforced at all places together. In particular every comparison maximal in the [order of expected local values](order.md) has (1)–(2) simultaneously on its support. Even maximality just in the tested infinite coordinate suffices for (1) there. This is agreement on a class of inputs, with an explicit choice of how to improve a comparison. It does not show that every original infinite law has (1).

## 2 · Stronger lower bounds

Let $Y$ have the same support as $Y_C$, with a possibly different **root of unity in $K$ on each word**. Write $\beta(C)=\tfrac12\log|C|$. The new archimedean law satisfies a lower bound in expectation and each original finite law satisfies a pointwise lower bound on its support,
$$
 \mathbb E_{\rm new} P_z(Y)\ \ge\ w(C)+\lambda\beta(C),\qquad
 P_v(Y)\ \ge\ w(C)\quad(v\text{ finite}).
\tag{3}
$$
The upper bounds are $h(Y)+\lambda\beta(C)$ and $h(Y)$. Equality in the lower bounds follows whenever $h(Y)=w(C)$. We allow products of arbitrarily many such factors, since these are again phase assignments on an abelian code. An affine coset is equivalent by local permutations.

**Scope.** When $h(Y)=w(C)$, the upper bound also gives equality at infinity on the whole support. For arbitrary phases the expected lower bound alone would not give the same conclusion. See [what is pointwise](codechoice.md#3--what-holds-pointwise).

## 3 · Why finite prices are already rigid here

For a nonzero tensor over the residue field, [anchors §3](anchors.md) defines a homogeneous ordinary geometry by taking the small-dilation slope on a norm-one lift. By convexity at zero,
$$
 h_0(\bar Y)\le P_v(Y).
$$
All the occupied entries survive reduction. In each ordering the free high digits of [dualgrid §2](dualgrid.md) give the full set of incoming symbols of a bijective decoding. The [boundary inequality there](dualgrid.md#1--what-an-exact-boundary-gives) applies directly to $\bar Y$ over the residue field. Its proof uses arbitrary nonzero coefficients, including in positive characteristic. It yields $h_0(\bar Y)\ge w(C)$. On unsigned codes the upper bound $h(Y_C)=w(C)$ is [ATG Theorem A.1][atg]. This proves (2) and the finite part of (3). At a trivial valuation the ordinary theorem and the same decoding lower bound apply directly.

## 4 · The reason for the arithmetic hypothesis

The signed boundary has very few free symbols compared with the volume of the box. A single archimedean sample might undervalue that boundary. In a **full comparison** the other embeddings can make up only a small shortfall, since each is itself bounded by the geometric value plus the log of the small boundary norm. The finite places cannot make up a shortfall at all. Thus each **individual infinite place in expectation** has nearly the whole geometric boundary value. No assumption of identical laws at different embeddings is needed.

This observation also leaves an arbitrary tensor attached to each copy as a test of the **old** law. Short decompositions, one random choice and compact selection turn that observation into simultaneous improvement. An unsaturated code at a positive-mass part of the support would give a strict improvement, which maximality excludes.

[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md
[adl]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=6
[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=92
