# The exact binary threshold

[Pair sums and crossings](eto.md) · [Proof status](etochecks.md)

Let $K$ be a field and $|\cdot|$ a multiplicative nonarchimedean valuation, allowing an arbitrary linearly ordered value group with zero. Fix $d<1$ in this value monoid. On the binary alphabet,

$$
 \exists A,B,C,D\in\mathrm{GL}_2(K),\quad
 |(A,B,C,D)W_2-X_2|_{\max}\le d
 \quad\Longleftrightarrow\quad |2|\le d.
$$

Here the maximum is over entries. The forward implication holds even for arbitrary $2\times2$ matrices. In a discrete valuation ring this means that the greatest depth is exactly the additive order of $2$, infinite in characteristic two. Over $\mathbb Q$ the only possible congruence modulo an integer greater than one is modulo two. For a composite modulus this follows by passing to each prime power.

## 1 · Sufficiency

Use the permutations of [Eto, v2, Remark 7.14](https://hexagonmath.org/pdf/2612.04265v2#page=36). Exchange the two letters on sites $a'$ and $b'$ simultaneously. Direct substitution gives

$$
 W_2'=X_2+2e_{0101}+2e_{1010}.
$$

## 2 · Necessity

Write $p,r$ for the rows at the first site as columns and $q,s$ at the second. Let $M(u,v)=C(uv^{\mathsf T}+vu^{\mathsf T})D^{\mathsf T}$ and arrange the four vertical matrices as

$$
 \begin{pmatrix}M_{00}&M_{01}\\M_{10}&M_{11}\end{pmatrix}=
 \begin{pmatrix}M(p,q)&M(p,s)\\M(r,q)&M(r,s)\end{pmatrix}.
$$

Define $[u,v]=u_0v_1-u_1v_0$, $\ell=-\det(C)\det(D)$,

$$
 a=\ell[p,q][r,s],\qquad b=\ell[p,s][r,q].
$$

Expand the binary determinant. It gives $\det M(u,v)=\ell[u,v]^2$. Polarizing the determinant on the two **off-diagonal** matrices gives the sign-sensitive identity

$$
\begin{aligned}
 a^2&=\det M_{00}\det M_{11},\qquad b^2=\det M_{01}\det M_{10},\\
 \det(M_{01}+M_{10})-\det M_{01}-\det M_{10}&=4a-2b.
\end{aligned}
$$

For a direct check, strip off $\det C\det D$. The mixed term for $ps^{\mathsf T}+sp^{\mathsf T}$ and $rq^{\mathsf T}+qr^{\mathsf T}$ is $-4[p,q][r,s]+2[p,s][r,q]$.

Under the stated approximation both diagonal determinants are units. Each off-diagonal matrix and their sum have entries of size at most $d$ and hence determinants of size at most $d^2$. Thus $|a|=1$, $|b|\le d^2$ and $|4a-2b|\le d^2$. Since $|2|\le1$,

$$
 |2|^2=|4a|\le\max(|4a-2b|,|2b|)\le d^2.
$$

This proves necessity without dividing by two or clearing denominators in the maps. A calculation only modulo the residue field would miss the depth bound.

## 3 · Boundary of the result

This identity uses two letters on each **input as well as output** leg. It is not a rank obstruction for an arbitrary larger binary restriction. In particular it cannot simply be iterated for maps that mix copies. Also $X_2$ itself is an exact lift. Showing a specific input cannot get closer says nothing by itself about the value of a general geometric functional on $W'_2$. The [lift test](wirelift.md) asks about all integral arrays congruent to the crossing, including this one.
