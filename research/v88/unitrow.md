# V88 · One integer test for the two square questions

[Finite result and sharpness](unitrowproof.md) · [Number fields](unitrowfield.md) · [Checks and handoff](unitrowchecks.md)

**Claim for review.** Imagine a proposed cheap substitute for two crossing wires. Look for an integer linear combination of the entries that gives zero on the substitute and one on the crossing. An exact congruence question lets the coefficients be arbitrarily large. The real-error question can be expressed by asking for polynomially bounded coefficients. A single such combination works at every prime.

Use $K,O,F,F_0,D(q),w,\Delta$ from [ascent §1](ascent.md). Thus $K$ is a number field, $F$ an ordinary plane flat with the sum law, $F_0$ its rational restriction, $w=4\log q$ and $\Delta=2\sqrt2$. Set $X=[q]^4$, $q\ge2$ and $H(u)=\max_{v\mid\infty}\|u_v\|_2$ with the Euclidean norm of all entries. Say $u$ is discounted if $0\ne u\in O^X$ and $d(u)=w-F(u)>0$. For $0<R\le\infty$ define the ideal
$$
 I_R(u)=\big(\ h\cdot D(q)\ :\ h\in O^X,\ h\cdot u=0,\ H(h)\le R\ \big)\ \subseteq O .
$$
Dots are bilinear. The ideal allows finite $O$-linear combinations. The individual rows act on the whole array and need not split into local maps. A **unit reading** below means precisely $h\cdot D=1$.

## 1 · Exact lifts

For a fixed nonzero prime ideal $\mathfrak p$ the following are equivalent.

* Every $U\equiv D(q)\pmod{\mathfrak p}$ with entries in $O$ has $F(U)=w$, at every $q$.
* Every discounted $u$ satisfies $I_\infty(u)\not\subseteq\mathfrak p$.

**Proof.** The cap $F(U)\le w$ comes from the four wires from the origin. A discounted lift defeats the second test, since each corresponding reading is zero modulo $\mathfrak p$. Conversely suppose $I_\infty(u)\subseteq\mathfrak p$. Choose $u_j$ of minimum $\mathfrak p$-valuation and put $a=u/u_j$. The entries of $a$ are in the localization $O_{\mathfrak p}$, with $a_j=1$. The row $e_i-a_i e_j$ kills $u$. Clear denominators by an element of $O\setminus\mathfrak p$. Its reading gives $D_i=a_iD_j$ in the residue field for every $i$. Some $D_i=1$, so $D_j=1$. Multiply $a$ by a common denominator outside $\mathfrak p$ and then by a representative of its residue inverse. This produces the discounted integral lift, since the total multiplier relative to $u$ is a nonzero scalar. The denominator here need not be a rational integer.

For $K=\mathbb Q,\mathfrak p=(2)$ this is precisely [Eto v2, (Ex)][ex]. For **all** primes together it asks that $I_\infty(u)=O$ on all discounted arrays. This is equivalent to an unrestricted unit reading, by combining finitely many of the rows. The single-prime version only requires a nonzero residue.

## 2 · Allowing real error

On the rational plane set $B(u)=\log(12\max(1,H(u)/q))$. If $F_0$ passes [Eto's (Err) as stated here](lower.md), then, for each integral nonzero $u$,
$$
 d(u)>\Delta(1+\log(12 B(u)))
 \quad\Longrightarrow\quad
 \begin{cases}
 I_{8q^{11}}(u)=\mathbb Z,\\
 \exists h\in\mathbb Z^X,\ H(h)\le128q^{23},\
       h\cdot u=0,\ h\cdot D(q)=1 .
 \end{cases} \tag{21}
$$
See the [finite proof](unitrowproof.md). The bound on a single row is independent of the height of $u$. The **hypothesis** depends on the height. [Over any fixed number field](unitrowfield.md) the two bounds become $C_K q^{11}$ and $C'_K q^{11+12[K:\mathbb Q]}$, with field constants also inside the double logarithm.

Here is an equivalent test at a single fixed $K$.

> For each $A\ge1,\epsilon>0$ there are arbitrarily large $q=2^n$ at which every nonzero integral $u$ with $H(u)\le q^A,\ d(u)\ge\epsilon\log q$ admits one unit reading with $H(h)\le q^{12+12[K:\mathbb Q]}$.

Indeed (21) and its field version give the requirement at **all sufficiently large sizes**, since the threshold is $O_{K,A}(1+\log\log q)$. In the converse direction any fixed polynomial row bound is enough. If the rational (Err) fails, [ascentproof §1](ascentproof.md) over $\mathbb Q$ produces, for all sufficiently large binary sizes, a rational integral $u$ with polynomial height and fixed fractional discount such that every integer row of a prescribed polynomial bound killing $u$ also kills $D$. Bound the entry size of $u$ there and multiply by $q^2$ to bound $H(u)$. Expand any proposed $O$-row in a fixed integral basis containing 1. Such a basis exists because $O/\mathbb Z$ is torsion-free. Each component is integral with entries bounded by a field constant times $H(h)$ and kills the rational $u$. The component at 1 would read 1 on $D$. Choose the prescribed exponent strictly larger than the tested one to absorb the constant. This is impossible.

Thus the sparse test also characterizes existence of one modular geometry below $F$, subject to [the ingredients in the field comparison](ascentchecks.md). The two square questions now concern the same readings. Going from the exact test at 2 to (Err) would already follow from a uniform size bound for **odd** readings in this regime by [ascentrows §1](ascentrows.md). We have no such deduction from (Ex).

[ex]: https://hexagonmath.org/pdf/2612.04265v2#page=38
