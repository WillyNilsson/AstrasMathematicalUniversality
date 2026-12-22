# V88 · Exactly when a prime detects a loss on a quadratic phase

[State and code](catalyst.md) · [Global and archimedean values](stabilizer.md) · [Crossing example](phasechecks.md)

**Status.** Hand theorem with [the rank of the character block](lean/V88/CharRank.lean) and [the concavity implication](lean/V88/LossScale.lean) checked separately in Lean. The local input is a whole-plane finite-place price $P_v$ **before domination** as in [localorbit §1](localorbit.md). Thus the number field and nontrivial absolute value, scalar rate $\lambda>0$, all finite-place integral point maps, product, regrouping and the half-perimeter direct sums are fixed. We do not need a product inequality or a probability law.

## 1 · Statement

Use the unnormalized group-basis representative $\psi$ of [catalyst](catalyst.md) over the number field, with unit phases, and fixed positions $y$. Let $p$ be the residue characteristic. Write $C_p$ for the $p$-primary subgroup of $C$. For a subset $I$ of the parties write
$$
 C_p[I]=\{x\in C_p:x_j=0\text{ for }j\notin I\},\qquad
 b_p(I)=\left|\operatorname{im}
 \big(C_p[I]\to\widehat {C_p[I^c]},\
         x\mapsto B(x,\cdot)|_{C_p[I^c]}\big)\right|.
$$
Set $I(g,t)=\{j:g\cdot y_j>t\}$ and
$$
 \delta_v=\frac{\sqrt{2\pi}}{2}\,
  \mathbb E_{g\sim\mathcal N(0,I_2)}\int_{\mathbb R}\log b_p(I(g,t))\,dt .
\tag{1}
$$
This is independent of the particular place over $p$. Put $h_*=w(S)/2$ at $y$. For $s\ge0$ define the **loss at dilation $s$** by
$$
 L(s)=s h_* - P_v(\psi;s y).
$$
Then $L(0)=0$, $L$ is concave, nonnegative and nondecreasing, and
$$
 \boxed{\quad\lim_{s\downarrow0}\frac{L(s)}s=\delta_v,\qquad
 0\le L(s)\le \min\!\left(s\delta_v,\ -\frac{\lambda}{2}\log|c|_v\right).\quad}
\tag{2}
$$
Consequently, for **every** $s>0$ the following are equivalent.

* $P_v(\psi;s y)<s h_*$.
* $\delta_v>0$.
* A straight line strictly separates the supports of two words $x,x'\in C_p$ for which $B(x,x')\ne1$.

The answer is independent of the choice of finite-place price. This classifies **strictness**, not the whole function $L(s)$. In particular $p\nmid c$ suffices for exact agreement even when $p\mid D$. For a trivial valuation one uses the ordinary spectral result directly, with no bad prime.

## 2 · Two slopes for every finite price

We give details because the local price need not come with a prescribed geometric majorant. At one site the price is exactly $\lambda\log N_v(X)$ with $N_v$ the maximum entry norm. Projection gives one direction and supplying the entries divided by a largest entry as a point map gives the other. The movement rule follows from a wire and integral contraction. It bounds $P_v(X;s y)-\lambda\log N_v(X)$ in absolute value by $O_X(s)$ by moving the sites from the origin. Joint convexity follows as in [anchors §3](anchors.md) by encoding over the valued field with zero auxiliary seminorm. This uses the finite-place rules alone.

There are two homogeneous ordinary geometries. At large scales
$$
 h_\infty(X;y)=\lim_{s\to\infty}s^{-1}P_v(X;s y)
$$
exists by convexity after subtracting the constant at the origin. Every field point map can be cleared by a scalar of fixed cost, which disappears on division by $s$. Products, grouping and the direct sums pass to the limit. At small scales, on norm-one lifts of nonzero residue arrays,
$$
 h_0(\bar X;y)=\lim_{s\downarrow0}s^{-1}P_v(X;s y).
$$
As in [anchors §3](anchors.md), two such lifts differ by an error of price at most $\lambda\log N_v(E)+O_E(s)$, uniformly negative for small $s$ when nonzero. Its contribution in a soft sum of width $sG$ disappears after division by $s$. At $G=0$ use the maximum. All residue point maps lift integrally, giving a spectral system over the residue field. Both geometries have the prescribed unit wires and label values.

The two slopes give $s h_0(\bar X;y)\le P_v(X;s y)\le s h_\infty(X;y)$ for norm-one inputs. For an unsigned code they coincide by [OpenAI ATG Theorem A.1][atg]. Hence all such prices agree on unsigned codes **before domination**. For $\psi$, [stabilizer §1](stabilizer.md) gives $h_\infty(\psi;y)=h_*$.

## 3 · Reduction and the loss of rank

The primary splitting of $A$ induces the primary splitting of $C$. Between summands of coprime order the bicharacter is trivial, so $Q$ is the product of its restrictions. Its value on any $\ell$-primary word is an $\ell$-power root of unity. Indeed if the order is $a$, then $Q(x)^a B(x,x)^{\binom a2}=1$ and $B(x,x)^a=1$. At $v$ all $p$-power roots reduce to one. The reduction of the prime-to-$p$ roots is injective, since for an $a$th root different from one reducing to one, $1+X+\dots+X^{a-1}$ would reduce to $a=0$ in the residue field.

Thus the $p$-part becomes the unsigned code $Y_{C_p}$, and the remaining factors retain the same pairing, with prime-to-$p$ alphabets. The latter have the same ordinary value on both sides by [the reversible formula](catalyst.md) and its scalar extension over the residue field. Equivalently compare their code $S$ before and after reduction by identifying the prime-to-$p$ roots. Hence the difference of the two slopes is precisely the difference of the ordinary values of $\psi_p$ and $Y_{C_p}$.

Fix a cut $I$ and work over $\mathbb C$ on this $p$-part. The support splits into disjoint rectangles, indexed by
$$
 C_p/(C_p[I]+C_p[I^c]).
$$
A representative $z$ gives the block on $z_I+x$ and $z_{I^c}+x'$ where $x\in C_p[I]$, $x'\in C_p[I^c]$. Two representatives with a common row or column are in the same class, and all entries in the indicated rectangle occur. After removing the scalar $Q(z)$ and the nonzero row and column factors, the block is $(B(x,x'))_{x,x'}$. Its rank is $b_p(I)$ since distinct character rows are independent. In the unsigned case every block has rank one. Thus the rank ratio is exactly $b_p(I)$. The Gaussian cut formula in [stabilizer §1](stabilizer.md) gives (1).

A nontrivial rank ratio on a cut of positive measure is equivalent to strict separation of such a pair of words. A strict separating line persists on an open set of directions and thresholds, and can be perturbed away from the finitely many remaining sites. Conversely almost every cut misses all sites on its boundary. Nontrivial image exactly means a pair with nontrivial bicharacter across that cut.

## 4 · Why the loss persists, and a uniform bound

The difference $L$ between a line and a convex function is concave. It is nonnegative by the upper slope and vanishes at zero. A strictly negative secant slope would eventually force negative values, so $L$ is nondecreasing. Its initial slope is (1) by §3. Hence $L(s)\le s\delta_v$. A positive initial slope gives strict positivity first at arbitrarily small scales and then at every positive scale.

For the other upper bound, extend $P_v$ if needed to the field of the root matrices, preserving the valuation as in [localorbit §1](localorbit.md). Use the **forward** transformations of [catalyst (1)](catalyst.md) with the unnormalized Fourier matrix. They are integral at every place. The output has one $\psi$ and $r$ copies of $cY_S$. By §2 the extended price gives the unsigned code exactly its geometric value. Hence
$$
 (1+2r)P_v(\psi;s y)
 \ge P_v(\psi;s y)+r\big(2s h_*+\lambda\log |c|_v\big).
$$
This proves (2). The absolute value of $c$ matters. Inverting the Fourier matrix for free at a prime dividing the alphabet would give a false equality.

## 5 · Sharp congruence floor for geometry

Erase just the phases on the $p$-primary code, retaining every other factor. The resulting lift has the same reduction, has entries over the original field, and has ordinary price exactly $h_*-\delta_v$ by §3. Whenever $h$ has a dominated local price, every integral lift $Z$ of this same reduction satisfies $h(Z)\ge h_0(\bar\psi)=h_*-\delta_v$. This uses the domination of the small-scale price by $s h(Z)$ at all scales. The same floor holds for a modular flat $F$ above such an $h$ and is attained by the displayed lift since its value is common to ordinary geometries. For this last conclusion the existence of the dominated price or of the modular minorant is important.

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=92
