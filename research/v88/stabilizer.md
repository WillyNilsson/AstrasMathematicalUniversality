# V88 · The same cancellation in three kinds of price

[Conversion](catalyst.md) · [Finite-place criterion](primegap.md) · [Checks and scope](phasechecks.md)

**Status.** Hand consequences of the reversible identity, [ATG Appendix A][atg], and the cited V88 hand bounds. The ordinary result uses no arithmetic assumption. The infinite-place equality requires agreement on unsigned codes. The correlation result uses a modular geometry or one of its specified extensions.

## 1 · Ordinary geometry

Use $\psi,C,S,c,D$ as in [the conversion](catalyst.md). At the given positions put $w_*=w(S)/2$. For **any ordinary spectral system on the whole Euclidean flat** over a characteristic-zero field of definition,
$$
 \boxed{h(\psi)=w_* .}
\tag{1}
$$
This uses the spectral sum law. It is not a statement for arbitrary preflats. To prove it, on a fixed positive-width set of sites use [ATG Proposition 3.1][extension] to extend the spectral point to a field containing the required roots of unity, holding all ground evaluations fixed. The formula (1) of [catalyst](catalyst.md), with unnormalized Fourier matrices and scalar factors ignored, gives
$$
 (1+2r)h(\psi)=h(\psi)+r h(Y_S).
$$
The value of the unsigned code $Y_S$ is already known on the ground field. Thus no extension of the **entire flat** needs to be chosen. Width zero is immediate. The same proof works in positive characteristic prime to $D$ with a quadratic phase taking values in the field and the compatible character labels. The labels can be identified through an isomorphism of the finite groups of roots over the two algebraic closures when comparing coefficients in different characteristics.

This is also the [Gaussian cut formula][atg] applied directly to $\psi$. Across each cut the identity implies
$$
 \operatorname{rank}(Y_S)=\operatorname{rank}(\psi)^2
$$
by multiplication and cancellation of the nonzero ranks. Thus the log ranks can be integrated. This derivation uses the **same local changes on every cut**, with no choice depending on the direction.

## 2 · Infinite places

Take an individual complex price at rate $\lambda$ assigning $w(S)+(\lambda/2)\log D$ to the unsigned code in question. In particular all prices on the supports of the improved or maximal laws of [codeagreement](codeagreement.md) have this property. Unitaries preserve the price in both directions. With the scalar in the normalized Fourier convention, (1) of [catalyst](catalyst.md) gives
$$
 2P_z(\psi)=P_z(Y_S)+\lambda\log(c/\sqrt D)
           =2w_*+\lambda\log c .
$$
Thus the **normalized state** $\psi/\sqrt c$ has price $w_*$, agreeing with the ordinary geometric value. This applies also to complex stabilizer states not defined over the ground field. Only the unsigned code needed to be there. A real sample with the same code values gives the corresponding result on real states by [a complex extension preserving the real price](complexlift.md).

## 3 · One prescribed modular geometry and all overlaps

Let $F$ be any modular flat over a number field in the plane. Given a fixed embedding in $\mathbb C$, let $X$ be a nonzero array over that field and $\psi$ any stabilizer target in the same format, with normalized overlap $\gamma>0$. A constant scalar on the target does not matter. Write $\Delta$ for half the perimeter of the site hull. Then
$$
 \boxed{F(X)+\Delta\log(\gamma^{-2})\ge w_* .}
\tag{2}
$$
This holds simultaneously on the one $F$. It also holds for arbitrary complex $X$ on any of the single complex extensions constructed in [cosine §3](cosine.md) that pass the unsigned code tests.

Indeed all target phases and changes are algebraic. Enlarge the number field with the chosen embedding and extend $F$ preserving all old values as in [cosine §2](cosine.md). Repeat the conversion with its returned copy and fresh blocks of $2r$ copies. For $n=1+2rk$ the product unitary sends $\psi^n$ to a scalar multiple of $\psi\otimes Y_S^{rk}$. Apply it to $X^n$ as well, obtaining $U_n$. The new cosine is $\gamma^n$.

There is a coordinate slice $U_{n,i}\ne0$ in the first factor with overlap at least $\gamma^n$ against $Y_S^{rk}$. In fact if all such overlaps are at most $b$, then for a target $v\otimes W$,
$$
 |\langle U_n,v\otimes W\rangle|
 \le b\|W\|_2\sum_i |v_i|\,\|U_{n,i}\|_2
 \le b\|W\|_2\|v\|_2\|U_n\|_2.
$$
This slice uses only local coordinate projections. Its price is at most $nF(X)$. The [unsigned correlation bound](cosine.md) therefore gives
$$
 n F(X)+n\Delta\log(\gamma^{-2})\ge rk\, w(S).
$$
Divide by $n$ and increase $k$. This proves (2). The coefficient remains sharp on common labels. We have neither assumed that the original $F$ is homogeneous nor inferred (2) for every ordinary complex spectral point.

## 4 · Exact reduction at one prime

Suppose now that $\psi$ in the displayed group basis is defined over $K$, with the indicated unit coefficients, and $F$ has a dominated finite price at $v$ for a homogeneous $h\le F$. For any $v$-integral $Z$ reducing to $\bar\psi$ we obtain
$$
 F(Z)\ge h(Z)\ge h_0(\bar\psi)
       =w_*-\delta_v
$$
by the residue geometry in [anchors §3](anchors.md) and [the calculation at the prime](primegap.md). For a modular flat the required $h$ can be chosen by [boundaryprice §1](boundaryprice.md) and the finite prices by the [unpinned comparison](bidirectional.md) and [anchors](anchors.md). In particular full value is retained at any good prime, with the additional cases of no visible interaction described there. In fact the lower bound is attained by a lift with the $p$-primary phases erased.

These are a one-place congruence statement and an overlap statement. Applying the whole two-error theorem to a transformed array with denominators would require tracking the Fourier factors. We do not assert that step here.

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=92
[extension]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=8
