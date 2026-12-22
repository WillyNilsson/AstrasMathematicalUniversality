# Can mixing binary copies raise the precision?

[Single-copy result](eto.md) · [Block proof](pairproof.md) · [Formal scope and controls](pairchecks.md)

**Answer over the rationals.** Let $n\ge1$ and $m>1$ be integers. Make arbitrary rational changes at the four sites of $W_2^{\otimes n}$. Each site may mix all its copies. The result can be integral and congruent to $X_{2^n}$ modulo $m$ **if and only if $m=2$**. Even singular local matrices are allowed in the necessity direction.

Together with [the three-site argument](eto.md) this gives, for the pair sum $W_q$ of [Eto v2, Remark 7.14](https://hexagonmath.org/pdf/2612.04265v2#page=35), the complete full-size criterion

$$
 \exists\ \text{such a reduction of } W_q^{\otimes n}\text{ to }X_{q^n}
 \quad\Longleftrightarrow\quad q=m=2,
 \qquad q,m\ge2,\quad n\ge1.
$$

It addresses the algebraic question in [Remark C.16](https://hexagonmath.org/pdf/2612.04265v2#page=63) and a power version. No claim that these proof methods or observations are new in the literature.

## 1 · A stronger statement with an arbitrary factor

Input $W_2\otimes T$, where $T$ is **any** four-site array of shape $(z,h,u,u)$ over a field with a multiplicative nonarchimedean valuation. Take $z,u>0$. Apply arbitrary linear maps to get output shape $(2z,2z,2u,2u)$. The second site may thus change size. Let $d<1$ bound the sizes of all entries of the difference from the two independent wires $\delta_{ij}\delta_{kl}$. Then

$$
 \boxed{|8|\le d^2.}
$$

The result holds for any linearly ordered value group with zero. [Lean](lean/V88/PairProduct.lean) checks the product statement in coordinates. Only the **final** array is tested for precision. There is no bound on entries or denominators of the maps. The tail array need not reduce to a crossing.

At a finite place in characteristic zero, using additive orders in the next display, depth $k\ge1$ requires

$$
 2k\le 3\operatorname{ord}(2).
$$

Thus every odd-residue place is excluded, and an unramified place above two allows at most depth one. At a ramified place above two the single-copy depth for $W_2$ itself is exactly $\operatorname{ord}(2)$ by [the determinant argument](etobinary.md). There can be a gap between this and the upper bound for powers. In characteristic two the swaps give exact equality.

For the rational claim take $T=W_2^{\otimes(n-1)}$, with the scalar one as the empty product. Test each prime power dividing $m$. For sufficiency, swap both primed bits in every coordinate. The lifted array then has the same reduction as the crossing modulo two. For $q>2$ use §3 of [the preceding result](eto.md) at any prime dividing $m$.

## 2 · Two ways the obstruction disappears

**Two shared labels.** Put $D=X_2$, $E=e_{0101}+e_{1010}$. Eto's swaps give $D+2E$. Multiplying bits 1 at each of the two horizontal sites by $-1$ gives $D-2E$. Average the two entire powers

$$
 \frac12\big((D+2E)^{\otimes n}+(D-2E)^{\otimes n}\big).
$$

This is a restriction of a direct sum of two copies by rational maps. One scalar $1/2$ can be placed at one site of each summand. All terms with an odd number of $E$ factors cancel. Every remaining error term is divisible by four. Thus exactly **two** shared labels are necessary and sufficient for an integral output modulo four at every positive power over $\mathbb Q$. Over a real norm the surviving terms need not be small. For $n=1$ the same average is exactly $D$.

**Smaller vertical output.** In $W_2$ fix the two vertical inputs to opposite bits. This leaves the horizontal swap matrix. With one horizontal permutation it is an identity. Tensoring with an independent pair of wires on the tail gives an exact crossing with the vertical size halved. The shape requirement matters.

## 3 · Why this matters and what remains

The single-copy obstruction in [the previous section](etobinary.md) might conceivably have disappeared under collective changes of basis. Instead it survives all powers over the rationals and disappears immediately at depth two upon adding a shared label. This isolates an actual difference between a local orbit and a sum of local images.

The modular comparison in [Eto v2, Definition 4.1](https://hexagonmath.org/pdf/2612.04265v2#page=16) requires arbitrary linear precision with subexponential shared width, heights controlled linearly in the exponent and an additional permitted real error. Neither the exclusion nor the two-label construction settles that question. In particular these results do not deduce the missing geometric four-bit lower bound for $W'_2$, a failure of (Ex), or a difference between the two authors' arithmetic witnesses. A natural next test is to measure the number of labels as the precision grows.
