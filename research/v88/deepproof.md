# V88 · Construction of the high-precision crossing

[Statement](deep.md) · [Endpoint](deepvalue.md) · [Formal core](deepchecks.md)

## 1 · An exact network over the integers of $K$

Fix a positive integer $L$, let $Q=q^L$, $u=\log Q$, and identify $D(q)^L=D(Q)$ by ordering the letters. Put
$$
 A=U^{\otimes L},\qquad E=D(Q)-A .
$$
Every entry of $E$ belongs to $\mathfrak p$. For a formal variable $z$ place the same polynomial array $A+zE$ at each cell of an $m$ by $m$ square where $m=2^k$. For $0<g<1$ put $r=g/m$. Cell centres are $(z_i,z_j)$ with $z_i=(2i+1-m)r$ for $0\le i<m$. The numerical offsets $z_i$ are independent of the formal variable. The four ports of a cell lie at displacements $\pm re_1,\pm re_2$ from its centre.

Take the ordered tensor product of the polynomial arrays, **before** making any contractions. Truncate at degree $j=\lfloor\theta m^2\rfloor$ with $0<\theta<1$ and evaluate the truncation at $1$. Denote this array of all ports by $V$. Put an equality contraction at each interior meeting of ports. For each of the $4m$ outside ports run a separate $Q$-letter wire to the unit-axis point on the corresponding side and contract at the old port. Group the $m$ outside letters at each unit-axis site. Call the resulting array $Z$.

Each coefficient of degree $a$ before contraction lies in $\mathfrak p^a$. Evaluation of the full product at $1$ yields one $D(Q)$ per cell. Each horizontal strand passes through unchanged and so does each vertical strand. Given matching boundary letters there is exactly one compatible interior assignment. The result is $D(Q^m)$. All contractions are integral and linear in $V$, so
$$
 Z\equiv D(Q^m)\pmod{\mathfrak p^{j+1}}.
\tag{77}
$$
In particular $Z$ is nonzero. The exponent exceeds $\theta m^2$. No prime, including one above 2, has been excluded.

## 2 · Keep the intermediate sums local

The geometry of degree $a$ is estimated by a binary tree. At height $h$ a node has $2^h$ leaves. Join two adjacent rectangles horizontally, then vertically, continuing with alternating directions. Their enclosing rectangle has sides bounded by $2r\,2^{\lceil h/2\rceil}$, including all ports. Half its perimeter is at most $4r\,2^{\lceil h/2\rceil}$. At a fixed height the rectangles are translates, with the same axis conventions. The swap used in [TileFrame](lean/V88/TileFrame.lean) only renames the two boundary directions. There is no assumption that $H$ is invariant under exchanging tensor factors at distinct sites while holding the sites fixed.

Write
$$
 a_0=(4-\delta)ru,\qquad b_0=\delta ru,\qquad d_0=r\log2.
$$
The geometry of $A$ in one cell is $a_0$. Every nonzero array of the cell format, in particular $E$ if nonzero, has value at most $4ru=a_0+b_0$ by sending four wires from the cell centre. In this calculation alone assign cost zero to a zero array. Since the upper bounds are nonnegative this preserves the upper product and finite sum estimates.

Let $F_h(a)$ be the cost of the degree-$a$ coefficient on a height-$h$ block. We claim
$$
 F_h(a)\le 2^h a_0 + a b_0 + d_0 B_h,\qquad
 B_0=0,\quad B_h=2B_{h-1}+f_h,\quad
 f_h=4\,2^{\lceil h/2\rceil}(h+1)\quad(h\ge1)
\tag{78}
$$
with $f_0=4$ as well. At a join use ordinary polynomial convolution. A coefficient past degree $2^h$ vanishes. Otherwise there are at most $2^h+1$ products of two child coefficients. Their degrees add to $a$ and their costs add as upper bounds. The extra cost of summing is at most the width of the **current rectangle** times $(h+1)\log 2$. This gives (78). Bounding all sums on the full square instead would lose the estimate.

At height $2k$ there is one more sum over the retained degrees. Its charge is at most $d_0 f_{2k}$. Direct induction gives
$$
 B_{2k}=52\cdot 4^k-(24k+52)2^k,\qquad B_{2k}+f_{2k}\le52 m^2.
$$
It follows that
$$
 H(V)\le (a_0+52d_0)m^2+j b_0.
\tag{79}
$$
Here $V\ne0$ since $Z\ne0$. All array additions have taken place inside their own formats before the external wires were introduced.

## 3 · Boundary cost and retained loss

The exact external charge, in log units, is
$$
 4u\sum_{i=0}^{m-1}\sqrt{(1-g)^2+z_i^2}
 \ \le\ mu\left(4(1-g)+\frac{2g^2}{3(1-g)}\right).
$$
Use $2\sqrt{b^2+y^2}\le 2b+y^2/b$ with $b=1-g$ and $\sum z_i^2=r^2m(m^2-1)/3$. This is the same connector computation as in [the metric proof](wireproof.md). The interior contractions are local. Adding the external charge to (79) gives
$$
 H(Z)\le mu\left(4-g\left((1-\theta)\delta-\frac{52\log2}{u}\right)
                 +\frac{2g^2}{3(1-g)}\right).
\tag{80}
$$
Choose $0<x<\delta$ with $G_1(x)>c$. Take $\theta>0$ small enough that $(1-\theta)\delta>x$ and take $g=1-(1+3x/2)^{-1/2}$. Choose a positive integer $B$ so large that
$$
 x+\frac{52\log2}{B\log q}\le(1-\theta)\delta,\qquad
 (4-G_1(x))(1+1/B)\le4-c .
$$
For each $L\ge B$ the right side of (80) is at most $(4-G_1(x))mu$.

## 4 · All binary sizes and coefficient heights

For $t=n\log2\ge B\log q$ choose the largest $m=2^k$ with $mB\log q\le t$, and set $L=\lceil t/(m\log q)\rceil$. Then
$$
 B\le L\le 2B,\qquad
 t\le mu\le(1+1/B)t,\qquad
 \frac{t}{2B\log q}<m\le\frac{t}{B\log q}.
$$
Retain $2^n$ of the $Q^m$ letters, using matching injections on opposite ends. The same projection carries $D(Q^m)$ to $D(2^n)$, preserves the congruence and cannot increase the geometric value. This gives the first two inequalities in (76) with $\kappa=\theta(\log2/(2B\log q))^2$.

At any embedding, put $M=\max_i(|A_i|+|E_i|)$ there. Every entry of $V$ is bounded in absolute value by $M^{m^2}$ by the product expansion with absolute values before truncation. For each outer assignment there are $Q^{2m(m-1)}$ interior assignments. Thus the same output obeys
$$
 \max_i |(Z_n)_i|\le Q^{2m(m-1)}M^{m^2}.
$$
Both $M$ and $Q$ are bounded independently of $n$, since $B\le L\le2B$ with $B$ fixed. The log height bound follows at all embeddings. The proof controls size of coefficients, with no small running-time claim for generating the full output.
