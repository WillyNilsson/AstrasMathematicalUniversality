# Can the two edge pairings lift the crossing?

[Binary threshold](etobinary.md) · [Proof status and tests](etochecks.md) · [Why the crossing matters](wirelift.md)

**Answer for a single copy.** At equal alphabet size $q\ge2$ and over the rationals, an integral point of the orbit reduces to the crossing modulo an integer $m>1$ exactly when $q=m=2$. In particular the algebraic exclusion for $q\ge3$ is very short. It also works at every nontrivial finite place of a number field.

**Source.** Tokuhiro Eto, *The integers we thought we knew*, [v2, Remark 7.14, pp. 35–36](https://hexagonmath.org/pdf/2612.04265v2#page=35), defines the example and gives the binary swaps. [Remark C.16, pp. 62–63](https://hexagonmath.org/pdf/2612.04265v2#page=63) gives an exclusion modulo 2 for $q\ge11$ by modular flats and asks about an algebraic argument. We address that particular observation. The source also discusses characteristic-zero orbit closures for $q=2$ in C.14. No claim of priority or comprehensive literature review.

## 1 · One slice

Order the indices as $a,a',b,b'$. With $\delta$ denoting equality of letters, write

$$
X(i,j,k,l)=\delta_{ij}\delta_{kl},\qquad
W(x,y,z,t)=\delta_{xz}\delta_{yt}+\delta_{xt}\delta_{yz}.
$$

Apply four arbitrary local matrices over a field $K$ to $W$. Write $p,q'$ for the transposes of a chosen row at each of the first two sites and $C,D$ for the last two matrices. On those two fixed indices the resulting vertical matrix is

$$
(Cp)(Dq')^{\mathsf T}+(Cq')(Dp)^{\mathsf T}.
$$

It has rank at most two. Fix **equal** horizontal output indices. For the crossing the corresponding matrix is the identity. If the vertical size is greater than two, a principal $3\times3$ minor of the purported lift is zero in $K$ and reduces to one. Impossible.

Only the final slice has to be defined over a subring $A\subseteq K$ admitting a unital map to a nonzero commutative ring. The four matrices need not be integral or invertible or even square. This proof survives Zariski closure since the minors are polynomial. The single-copy conclusion for $q=2$ uses [a different calculation](etobinary.md).

## 2 · A capacity inequality at three sites

Let $U$ be an array over a valuation ring $R$ of a field $K$. Write $U_{ij}$ for its $v\times v$ matrix slices, $1\le i,j\le h$. Suppose they reduce to $\delta_{ij}I_v$ under a unital homomorphism to a nonzero commutative ring. Suppose over $K$ we can write

$$
 U_{ij}=\sum_{t=1}^r P_{it}J_{tj}+C L_{ij}+ M_{ij}D
 \quad\text{with}\quad C\in K^{v\times s},\quad D\in K^{t'\times v}.
$$

The first site uses $r$ directions, and the two vertical sites use $s$ and $t'$ directions. No constraint is imposed on the second site. Then

$$
 \boxed{h\le r\quad\text{or}\quad v\le s+t'.}
$$

Indeed if $h>r$, choose a nonzero row $x$ with $xP=0$. Divide by an entry of greatest valuation **in the multiplicative convention** (largest absolute value). All entries now belong to $R$ and some $x_j=1$. The slice $\sum_i x_i U_{ij}$ reduces to the identity, so its determinant is nonzero. Its displayed factorization has inner size $s+t'$, as claimed. This is the slice-cover obstruction for the three chosen sites.

## 3 · One factor suffices, even if the other copies interact

Start with $W_Q\otimes T$, where $T$ is **any** four-site array over $K$ with dimensions $(w,w',y,z)$. Apply arbitrary separate maps on the four enlarged sites to output dimensions $(h,h,v,v)$. Suppose the result is integral over $R$ and reduces to the crossing. For every $0\le d\le q=|Q|$,

$$
 \boxed{h\le(q-d)w \quad\text{or}\quad v\le d(y+z).}
$$

To see this, denote the blocks of the four maps by $A_x,B_x,C_x,D_x$ for letters $x\in Q$, taking $D_x$ transposed. Write $T_{ab}$ for its $y\times z$ slices. The output is

$$
\begin{aligned}
 U_{ij}&=\sum_{x,a} A_x(i,a)\big(C_x L_{ja}+ M_{ja}D_x\big),\\
 L_{ja}&=\sum_{u,b} B_u(j,b)\,T_{ab}D_u,\qquad
 M_{ja}=\sum_{u,b} B_u(j,b)\,C_u T_{ab}.
\end{aligned}
$$

Choose $d$ letters. For these use their $C_x,D_x$ blocks, concatenated vertically or horizontally as appropriate. For the remaining letters use $(q-d)w$ columns of the first map. Apply §2. The argument allows arbitrary mixing inside each enlarged site.

For **every positive power** $W_Q^{\otimes n}$ use $w=y=z=q^{n-1}$ and $d=1$. Keeping all $q^n$ letters on the first wire forces $v\le 2q^{n-1}$. In particular no positive power for $q>2$ has a full-size reduction to the crossing. This is a fixed-size statement at each power. The estimate alone loses only a constant factor on one wire.

## 4 · Why the placement of the quantifiers matters

One could try to bound every slice of $W_Q^{\otimes2}$ by four. This fails. Use the horizontal rows $p_{x_1x_2}=\delta_{x_1x_2}$ and $q'_{y_1y_2}=\delta_{y_1y_2}$. Over $\mathbb Q$ the resulting vertical matrix is $2(S+\Omega\Omega^{\mathsf T})$, with $S$ the swap of letters and $\Omega_{ij}=\delta_{ij}$. It is invertible since $S$ is an involution fixing $\Omega$ and $1+\Omega^{\mathsf T}\Omega=q+1$. Its rank is $q^2$. The proof finds **one** direction on the first site which works against all partners on the second.

This does not settle Eto's (Ex), compare two specific prices, or exclude a two-error simulation. The latter permits a subexponential number of summands and a real error term. Even in the exact congruence problem adding a shared label of size $m$ changes $w,y,z$ by that factor. The binary case passes the one-letter rank test. [The next calculation](etobinary.md) shows precisely where a second-order obstruction begins.
