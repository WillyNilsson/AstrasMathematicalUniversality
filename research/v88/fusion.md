# V88 · Three bits for the smallest exceptional square example

**Status.** Hand theorem for review. We address [Eto v2, Remarks 7.14 and C.14][eto], using only the axioms of a rational **preflat**. The modular case already has the full answer by Eto Theorem 7.11. Here we retain the weaker geometric assumptions. No claim of priority.

## 1 · Result

Use the four terminals and bit units of [transverse](transverse.md). In the order $a,a',b,b'$ let
$$
 X_2=\sum_{i,k\in\{0,1\}} e_{iikk},\qquad
 W'_2=X_2+2e_{0101}+2e_{1010}.
$$
Then, for every preflat,
$$
 \boxed{3\le F_1(W'_2)\le4.}
\tag{1}
$$
In the original natural-log units this is $3\log 2\le F(W'_2)\le4\log 2$. The same holds for Eto's $W_2$ by interchanging the two basis labels at $a'$ and $b'$. His general two-point bound gives $2\sqrt2$ bits. The proof below does not establish four bits. It does not give a new solution to the full congruence problem.

The argument treats the tensor as a two-by-two matrix with operator entries. By a change of signs its map from $(a',b)$ to $(a,b')$ is twice the swap minus the identity. Adding just one extra two-dimensional system at $a'$ produces blocks of dimensions differing by two. The price inequalities on this whole family yield a nonnegative concave sequence, which cannot decrease.

## 2 · Operators on binary forms

Let $V_m$ be the rational homogeneous polynomials of degree $m$ in $x_0,x_1$, of dimension $m+1$. Put $\partial_i=\partial/\partial x_i$ and for $i,j\in\{0,1\}$ set
$$
 L_m(u)_{ij}=u\delta_{ij}I+x_j\partial_i \qquad(u\in\mathbb Q).
\tag{2}
$$
Use these as the vertical matrices of a four-leg tensor, with the input basis at $b$ and output basis at $b'$. For $m=1$ the entries of the array are $u\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}$ in order $i,j,k,l$. Hence
$$
 (W'_2)_{ijkl}=(-1)^{i+k}\,2\,(L_1(-1/2))_{ijkl}.
\tag{3}
$$
The signs and nonzero scalar are invertible local maps. Our argument works for every fixed $u\in\mathbb Q\setminus\{0,-1,-2,\ldots\}$. In particular $u=-1/2$ is allowed. In the monomial basis the $(1,1)$ slice of (2) has diagonal $u,u+1,\ldots,u+m$, so is invertible. Define $e_m=e(L_m(u))$ using [transverse (1)](transverse.md). We have $0\le e_m\le2$ and $e_0=2$.

## 3 · The two blocks

For $m\ge1$ put $s=u+m$. Form $M=L_m(u)\star L_1(s)$ by the **ordered** operation (3) of [transverse](transverse.md). This is a tensor with matrices acting on $V_m\otimes V_1$ of dimension $2(m+1)$. We claim there is one block triangularization, simultaneously for all four matrices, with diagonal blocks
$$
 \boxed{s L_{m+1}(u),\qquad (s+1)L_{m-1}(u).}
\tag{4}
$$
Both scalar factors are nonzero. We spell out the computation to avoid an implicit change of order or a change of spectral parameter.

Use $y_0,y_1$ for the second factor and write $f=f_0(x)y_0+f_1(x)y_1$. Consider the sequence
$$
 0\longrightarrow V_{m+1}\xrightarrow{J}V_m\otimes V_1
 \xrightarrow{\pi} V_{m-1}\longrightarrow0,\quad
 Jg=\sum_k y_k\partial_k g,\quad \pi f=\partial_0 f_1-\partial_1 f_0 .
$$
This is exact. The gradient is injective on homogeneous forms of positive degree, the two mixed derivatives commute and $\pi$ is onto by integrating in $x_0$ over $\mathbb Q$. The dimensions agree.

By multiplying (2) in the prescribed order, with $D_{ij}=x_j\partial_i$,
$$
 M_{ij} f=s(u\delta_{ij}+D_{ij}) f+
        y_j\left(u f_i+\sum_k x_k\partial_i f_k\right).
\tag{5}
$$
On $Jg$, Euler's identity gives $\sum_k x_k\partial_i\partial_k g=m\partial_i g$. Thus $M_{ij}J=sJ L_{m+1}(u)_{ij}$ by differentiating $x_j$ in $J D_{ij}$.

For the quotient use $B_0=-\partial_1$ and $B_1=\partial_0$, so $\pi(y_j h)=B_jh$. With $a_0=f_1$ and $a_1=-f_0$ one has
$$
 \pi(D_{ij}f)=D_{ij}\pi f+\partial_i a_j,\qquad
 B_j f_k=\delta_{kj}\pi f-\partial_k a_j.
$$
Expanding the last term of (5) gives
$$
 B_j\left(u f_i+\sum_k x_k\partial_i f_k\right)
   =u\delta_{ij}\pi f+D_{ij}\pi f-(u+m)\partial_i a_j .
$$
Indeed the derivative on $x_k$ contributes $-\partial_i a_j$, and Euler on $\partial_i a_j$ supplies the remaining $-(m-1)\partial_i a_j$. The extra terms cancel, so $\pi M_{ij}=(s+1)L_{m-1}(u)_{ij}\pi$. Taking a basis adapted to the image of $J$ proves (4). This is the elementary symmetric-power calculation behind fusion of the rational two-dimensional $R$-matrix. Only the displayed identities are used.

## 4 · The forced bound

Apply [transverse (4) and (5)](transverse.md), first with fixed $m$, to obtain
$$
 e_m\ \ge\ e(M)\ \ge\
 \frac{m+2}{2(m+1)}\,e_{m+1}
       +\frac{m}{2(m+1)}\,e_{m-1}.
\tag{6}
$$
The first inequality consumes the extra vertical pair at $a'$. The second reorders horizontal factors only **after** the common vertical block label has been copied. No rate of convergence in (1) of transverse uniform in $m$ is required.

Now $b_m=(m+1)e_m$ is nonnegative, $b_0=2$, and $2b_m\ge b_{m-1}+b_{m+1}$ for every $m\ge1$. Its forward differences are nonincreasing. A strictly negative difference would eventually force a negative term, so
$$
 b_m\ge 2,\qquad
 F_R(L_m(u))\ \ge\ 2R\log(m+1)+\frac{2}{m+1}.
\tag{7}
$$
Taking $m=1$, $u=-1/2$ and $R=1$ proves (1).

Two limitations are exact. If $F_1(W'_2)=3$, then $e_1=1$ and $b_1=b_0$. This forces $b_m=2$ for all $m$. In particular any strict improvement of (7) for **the limit** at any $m$ would improve (1). On the other hand $e_m=2/(m+1)$ satisfies (6) with equality. This recurrence and the nonnegativity bounds alone cannot reach four. We do not know a preflat realizing this numerical sequence.

[eto]: https://hexagonmath.org/pdf/2612.04265v2#page=36
