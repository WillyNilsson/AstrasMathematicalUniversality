# V88 · Can one specified lower geometry stay below another after extension?

[Proof](fieldorderproof.md) · [Choosing one member of a family](fieldchoice.md) · [Controls and handoff](fieldorderchecks.md)

**Claim for review.** For a finite Galois extension there is an exact test using only readings of the two rules over the ground field. Start with one rational tensor made from a full list of conjugate factors. Remove **one** factor before taking a trace and evaluate the second rational tensor. Compare the losses. This works over any number field as ground field.

[The preceding comparison](ascent.md) guarantees some modular minorant after extension when one exists downstairs. The question here is whether the same **prescribed** minorant can be kept. The theorem gives a criterion, including the smallest possible multiplicative relaxation. It does not show that the criterion is automatic for tensor flats.

## 1 · Two ground tensors

Fix a finite Galois extension $L/K$, group $\Gamma$ of order $d$, and ordinary flats $H,F$ over $K$ with $H\le F$. Fix **any** ordinary extension $f$ of $F$ to $L$. Use the same hypotheses about ordinary prices, widths and local maps as in [ascent](ascent.md). All prices are logarithms. A factor $s\ge1$ below multiplies a log price as an upper bound. No claim is made that rescaling this way preserves the wire normalization.

For every nonzero $L$-tensor $X$ on any finite set of sites $S$ of positive width $W$, put
$$
 N=\bigotimes_{\sigma\in\Gamma}\sigma X,\qquad
 C=\bigotimes_{\sigma\ne1}\sigma X .
$$
Use the unit for an empty product, keeping the sites. For $U=N,C$ define the **ground** tensor
$$
 E(U)_{(i_v,j_v)_{v\in S}}=
    \operatorname{Tr}_{L/K}\!\left(U_{(i_v)}\prod_{v\in S}e_{j_v}\right)
$$
using any $K$-basis $(e_j)$ of $L$. Write $A_X=E(N)$ and $B_X=E(C)$. These do not depend on the basis up to invertible local maps. Each is nonzero. Moreover $B_X$ is an ordinary restriction of $A_X$ over $K$. Normalize one nonzero entry of $X$ to one first. The resulting change of scalar inside a trace amounts to an invertible linear change in the basis tag at a single site. Now project the omitted copy onto that entry.

For any ground flat $P$, set $J_P(X)=P(A_X)-P(B_X)\ge0$. This is an ordinary difference of two evaluations. The sites and width stay the same.

## 2 · Exact criterion

For any $s\ge1$ the following are equivalent.

1. Some **one** ordinary extension $h$ of $H$ to $L$ satisfies $h(Y)\le s f(Y)$ on every placed tensor $Y$.
2. On each $Y$ separately some extension of $H$ works against this fixed $f$.
3. For every $X$ as above,
   $$
   \boxed{\quad J_H(X)\ \le\ s\,J_F(X).\quad} \tag{16}
   $$
4. For every $X$, the minimum of the $H$-extension readings on $X$ is at most $s$ times the minimum of the $F$-extension readings there.

In particular, at $s=1$, write $\delta=F-H$ on nonzero ground tensors. The entire extra requirement is
$$
 \boxed{\qquad \delta(B_X)\le\delta(A_X)\quad\text{for all }X.\qquad} \tag{17}
$$
This compares how much the two rules charge for the **removed factor**. A strict reversal on a single pair rules out every compatible extension. Requiring monotonicity of $\delta$ on all ordinary restrictions would be much stronger. Every tensor is a restriction of a sufficiently large shared label, where the difference is zero.

The criterion is independent of which extension $f$ was specified. The least possible factor, with $0/0$ taken as 0 and a positive numerator over zero as $+\infty$, is
$$
 \max\left(1,\ \sup_X\frac{J_H(X)}{J_F(X)}\right).
$$
If finite, this factor is attained by a single extension. It can also be written using the two minima in 4. The supremum over all $X$ may require unbounded dimensions. No decision procedure is implicit.

## 3 · Why it matters for arithmetic

If the prescribed $H$ is modular then **every** ordinary extension of it is modular by [the field argument](ascent.md) §2. The same proof starts at $K$. Thus (17) is precisely what is needed to keep that $H$ under the given upper extension with no loss. If $H$ was minimal among modular flats then the extension remains minimal by §3 there. For prescribed homogeneous data with the required arithmetic estimates one may then apply the earlier [law transfer](fieldlaws.md) and [simultaneous system](allplaces.md), with the hypotheses of those notes. The criterion itself is ordinary geometry and says nothing about which laws were selected independently.

One may prescribe the upper rule on a whole algebraic closure. In that case test (16) on every finite normal extension over $K$ to get a single lower extension on the closure. For any finite requests pass to a common finite normal field and apply the criterion there. Extend that lower rule as an ordinary flat to the closure by compatible finite extensions and compactness. The closed conditions on finitely many readings now have the finite intersection property. Conversely a simultaneous choice restricts to each finite normal field. For a single **nonnormal** extension use the pointwise test against the actual upper extension in [fieldchoice](fieldchoice.md), with the minimum recovered from a normal closure. Requiring an order on the whole normal closure would add conditions.

## 4 · A sufficient condition using one tensor

If $f$ is invariant under $\Gamma$ then every extension of $H$ works. More generally, suppose some $L$-array $Z$ gives a **unique maximizing upper function** in the orbit, and its maximum is also attained by a lower extension. Then (17) holds. Only uniqueness as a function matters, so several group elements may give this same maximizer. The equality needed here can be tested using the two limits of $P(E(Z^n))/n$. See [the proof](fieldorderproof.md) §4. Equality on shared labels alone is insufficient for this argument since it does not separate distinct conjugates.
