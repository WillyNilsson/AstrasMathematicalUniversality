# V88 · Reading the square with one short row of integers

[Field result](ascent.md) · [Proof](ascentproof.md) · [Checks](ascentchecks.md)

The row is an arbitrary array of integer coefficients. It acts by a dot product on all entries, with no requirement that it split into maps on the four sites. It annihilates the proposed approximation exactly and returns an **odd** number on the ideal crossing. This is a certificate conditional on a geometric price inequality. The price itself need not have an effective formula.

## 1 · An equivalent test with no error terms

For a fixed rational flat $F_0$ the following condition is equivalent to (Err).

> For every $K\ge1,\epsilon>0$ there are arbitrarily large binary sizes $q$ such that every nonzero integral $u$ on the square with $\|u\|_\infty\le q^K$ and $F_0(u)\le(4-\epsilon)\log q$ admits an integral row $h$ with
> $$
>     \|h\|_\infty\le q^{14},\qquad h\cdot u=0,\qquad
>     h\cdot D(q)\text{ odd}. \tag{14}
> $$

In the forward direction all sufficiently large $q$ work, binary or otherwise. Even $8q^{13}$ in place of $q^{14}$ works. For the converse **any fixed positive exponent** in (14) suffices as a hypothesis. Indeed if (Err) fails, the finite bound (10) fails at some rational square with ideal $(2)$ by [tolerance §§2–3](tolerance.md). Apply [ascentproof §1](ascentproof.md) with $P=\mathbb Q$ and $S$ sufficiently large. It produces violations at all sufficiently large binary sizes for one fixed $K,\epsilon$.

## 2 · The finite alternative

Let $u,D\in\mathbb Z^N$, $R>0$, and $N^3/R<\eta$. Then at least one of the following holds.

* There is an integral $h$ with sup norm at most $R$ killing $u$ and reading an odd integer on $D$.
* There are $c\in\mathbb Q\cap[0,1]$ and $z\in\mathbb Z^N$ with $\|D/2-cu-z\|_\infty<\eta$.

**Proof.** Use the [effective torus theorem in the AAC library][torus] on the subgroup $\mathbb R u+\mathbb Z^N$ with target $D/2$. Every integral character on the group, represented by an integer row, kills the entire line since the integer-valued linear map on this line must vanish. If the first case fails, every such character of bound $R$ has integer reading on $D/2$. The theorem gives distance at most $N^3/R$ to a member of the group. Reduce the coefficient of $u$ modulo 1 and absorb the integral part into $z$. Approximate the fractional part by a rational in $[0,1]$ within $(\eta-N^3/R)/(1+\sum_i |u_i|)$. This proves the alternative. The [Lean proof](lean/V88/AscentRat.lean) treats any phase $tD$ with the corresponding integrality hypothesis. The two cases need not be exclusive.

For the forward implication of §1 choose $R=8q^{13}$, $N=q^4$, $\eta=1/(4q)$. In the second case put $T=2cu,\ G=2z,\ L=D-T-G$. Then $u_L\le1/2,\ u_T\le2q\|u\|_\infty$ in the notation of [tolerance](tolerance.md). In particular $c\ne0$. Taking $B=\log(8q\max(1,\|u\|_\infty))$ in (3) there shows
$$
 4\log q-F_0(u)
   \le \Delta\big(1+\log(8B)\big).
 \tag{15}
$$
This is $o(\log q)$ at polynomial size. Thus a violation of the displayed upper bound on the loss forces the short odd reading at that particular size.

## 3 · Why the height limit is present

Take $q^2$ rows and columns, numbered from zero. The array $u_{ij}=2^{k(q^2-1+i-j)}$ in the two-wire flattening is integral of geometric value zero by the four-vector factorization of [tolerance §4](tolerance.md). If $\|h\|_\infty\le R$ and $2^k>q^2 R$, then $h\cdot u=0$ forces every sum on a fixed difference $i-j$ to vanish. Indeed the base-$2^k$ digits in this signed expansion have absolute value strictly below the base. Reduce modulo the base and divide, repeatedly. The middle sum is the reading of $D(q)$. The height of $u$ is far outside the polynomial-size hypothesis for large $q$. Arbitrary real rescaling of the original line would obscure this restriction. We measure the height of an **integral representative**.

[torus]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Lib/GeometryOfNumbers/Transference.lean#L217-L229
