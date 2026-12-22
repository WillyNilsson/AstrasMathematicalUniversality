# V88 · What the rational square test controls over number fields

[Proof](ascentproof.md) · [One short row](ascentrows.md) · [Scope, checks and handoff](ascentchecks.md)

**Claim for review.** Fix an ordinary geometric rule on a number field. Whether it admits a **single modular rule below it on the whole plane** is completely determined by its restriction to rational entries. In particular every ordinary extension of the same rational rule gives the same answer to this existence question. The extension is free to price the new tensors differently.

There is also a direct proof from the rational square test to the number-field inequality. It uses short integral forms and the ordinary geometry, without extending any modular minorant or using a Liouville estimate. The main formal step [in Lean](lean/V88/AscentTogether.lean) assembles the factors with a separate precision choice for each one. The applications to tensor geometries are hand arguments.

## 1 · Statement

Use an arbitrary number field $K$, $O=\mathcal O_K$ and an ordinary flat $F$ over $K$ on the Euclidean plane. We use the geometric rules of [Eto v2, Definition 3.1][flat] with local linear maps over $K$, including the sum law. Equivalently one may use the ordinary spectral flats in [OpenAI's elliptic RH manuscript, §3.2][ell]. We use their ordinary width, addition, joint convexity and translation properties as in [the square proof](toleranceproof.md). The geometric arguments for these properties use the same local maps over a number field. Modularity here means monotonicity on all finite supports for [that manuscript's Definition 3.31][ell], with the house at infinity, integral representatives and dyadic matrices. See [the precise comparison](modular.md). No minimality or homogeneity is assumed.

Write $F_0$ for the restriction of $F$ to $\mathbb Q$. Keep the four sites, $D(q)$, $w=4\log q$ and $\Delta=2\sqrt2$ of [tolerance §1](tolerance.md). The house of an entry is the maximum of its complex absolute values. All tests are at a **fixed** $F$. The following conditions are equivalent.

1. **Rational square.** $F_0$ satisfies (Err) in [lower §1](lower.md).
2. **Every number-field square.** For every $q\ge2$ and every
   $$
     D(q)=T+L+G,\qquad T,L\text{ over }K,\quad G\in\mathfrak a
       \text{ entrywise}
   $$
   with $\mathfrak a$ any nonzero proper ideal of $O$, put $p_X=\exp((F(X)-w)/\Delta)$ off zero and use weight zero at zero. For every $a\in\mathbb R$, if at each infinite place $v$ one can choose $x_v\le0$ with
   $$
       \max_{|t|=e^{x_v}}\|L_v+tT_v\|_F/q < e^{a x_v},
   $$
   then for all $z\ge0$
   $$
     \boxed{\quad e^{az}\le e^z p_T+p_L .\quad} \tag{10}
   $$
   Here $\|\ \|_F$ is the Frobenius norm. No denominator restriction occurs. The two explicit loss bounds of [tolerance §2](tolerance.md) hold using maxima of the normalized sizes at infinity.
3. **One binary test.** At arbitrarily large $q=2^n$, for all such decompositions with $\mathfrak a=2O$, test (5) of [tolerance §3](tolerance.md) holds using maxima over infinite places. In particular the real error may have relative Frobenius size $1-1/\log q$.
4. **No cheaper supply.** Put $D=D(2)$. On every finite enlarged set of sites and for every $a\ge1$ integral, $D^a\preceq_M V$ implies $F(V)\ge4a\log2$ for every nonzero integral supply $V$ over $K$.
5. **One lower modular flat over $K$.** Some modular $H$ satisfies $H\le F$ everywhere. One may require $H$ homogeneous and minimal among modular flats on this plane.
6. **One lower modular flat over $\mathbb Q$.** Some modular $H_0$ satisfies $H_0\le F_0$ everywhere on rational entries.

The [separate row condition](ascentrows.md) gives another equivalent rational test involving **one integral vector** per underpriced array. The proofs of $1\Rightarrow2\Rightarrow3\Rightarrow4\Rightarrow5\Rightarrow6$ use no modular square lemma. The closing step $6\Rightarrow1$ uses [Alpöge's square lemma as stated in Eto, Theorem 5.11][sq]. For $1\Rightarrow2$ we use the effective form of Kronecker's theorem in [the pinned AAC library][torus].

## 2 · Two different preservation questions

**A common lower choice.** It is enough to pass the rational test once, even if the given $F$ is over a larger field. If $F$ is minimal among ordinary flats over $K$, the resulting $H$ must be $F$. For that choice [the calibration](cold.md), [minimality and the ground tests](groundtests.md), and the [comparison of finite laws and adelic estimates](numberlaws.md) apply with their stated external inputs. This includes the choice of a common global geometry. If $F$ is nonminimal, the conclusion in 5 only promises a lower choice. In particular we do not claim a lift below $F$ of an **arbitrarily prescribed** strict minorant in 6.

**The very same values.** When $F_0$ itself is modular, every ordinary extension $F$ to $K$ is modular. Indeed, extend $F$ further to a finite normal closure $P/\mathbb Q$ by [ordinary extension](rigidity.md) §5. Independently extend $F_0$ to a modular flat over $P$ by [the global AAC extension](ground.md) §§1–3 and the [whole-plane correspondence](blocks.md) §5. These two ordinary extensions of the same $F_0$ differ by one element of $\operatorname{Gal}(P/\mathbb Q)$. This is the ordinary trace argument of [Rodgers R2 §4][rod] and [localorbit §2](localorbit.md). For completeness, on any nonzero array $U$ the ground trace array of $U^m$ from (1) there has price between $m\max_\sigma F_P(\sigma U)$ and that quantity plus the width times $\log[P:\mathbb Q]$. The change of basis is invertible, and taking a direct sum over conjugates accounts for the additive term. Hence both extensions have the same maximum on each orbit. A product with positive integer multiplicities separates the finite union of distinct conjugate functions, so the two maximizing conjugates on this product must be identical functions. The argument does not require homogeneous extensions. The house, dyadic denominators and integral errors are invariant under conjugation, and modularity restricts. This proves the assertion. The converse is restriction.

## 3 · Minimality even for a nonnormal extension

Any two comparable ordinary extensions $A\le B$ of the same $F_0$ to $K$ are equal. Extend $A,B$ separately to $a,b$ over $P$. They belong to the same finite orbit of functions by §2. Choose a nonzero $P$-array $U$ on which $a$ is the unique maximizing **function** in that orbit. Indeed first use a product separating the distinct functions, then conjugate its entries to put $a$ on top. With one function the conclusion is immediate.

Use the trace encoding again, this time over **$P/K$**. Applied to $U^m$ and divided by $m$, the inequality $A\le B$ gives in the limit
$$
 a(U)=\max_{\tau\in\operatorname{Gal}(P/K)} a(\tau U)
 \le \max_{\tau\in\operatorname{Gal}(P/K)} b(\tau U)\le a(U).
$$
Thus $a=b\circ\tau$ as functions for some $\tau$ fixing $K$. Restrict to $K$. This avoids assuming that comparable extensions on $K$ stay comparable after extending them to $P$.

Consequently any extension of a minimal ordinary $F_0$ is minimal among ordinary flats. The same holds for a minimal modular $F_0$ within the modular class by §2. More generally **any specified set of values on the ground field has a fiber of pairwise incomparable ordinary extensions if it determines the entire ground flat**. The argument works with any number field as ground field.

[flat]: https://hexagonmath.org/pdf/2612.04265v2#page=8
[ell]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-Riemann-hypothesis-for-elliptic-curves-over-Q-and-their-symmetric-powers-December-19-2026/paper.pdf#page=132
[sq]: https://hexagonmath.org/pdf/2612.04265v2#page=24
[torus]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/GeometryOfNumbers/Transference.lean#L217-L229
[rod]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md
