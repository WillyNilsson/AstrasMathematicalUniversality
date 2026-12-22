# V87 · What a local measurement can miss

WITNESS-087. Three tests of the comparison. The first is a sharpening of a step in the public Lean argument at the level of its hypotheses. The second separates the line value from every matrix flattening. The third follows a hint in both groups' accounts of abc. These are proof drafts. None assumes either group's headline conclusions.

## A · A residual term in the twisted-lattice comparison

The source is [TwistedLattice.lean, especially the last two results][tw]. Use its notation. Let $y,z$ be a completed basis of sizes $n,n'$ and $d=n+n'>0$. Write $G_\xi$ for the Gram **matrix** of its lifts under the injective map for twist $\xi$, and $Z(\xi)$ for the squared volume of that map. The source compares

$$
0\le c+2\delta+n'(b_{\rm short}+b_{\rm denom})+b_{\rm volume}.
\tag{1}
$$

The upper bound $c$ in `CovolumeLe` controls the log determinant of the Gram matrix formed **after applying** each automorphism $\sigma$ to the coordinates of the original family at the trivial twist. The auxiliary family costs $b_{\rm short}$ per vector. The parameter $\delta$ bounds the weighted sum of local clearing costs. The two other bounds are for heights of scalar families. Here is a refinement using the part of the local determinant left over after clearing.

Keep **all** the assumptions of the cited theorem and choose witnesses to its index bound. At each isomorphism $\iota$ above $p$, its matrix $U_\iota$ carries the $y$ family into the integral lattice for **every** allowed twist. Its determinant has valuation at most $a_p$, with $\sum_p a_p\log p\le\delta$, normalized by $\nu_p(p)=1$. Set $\bar\iota(x)=\iota(\bar x)$ and $\xi=\theta(\iota)$, the allowed twist chosen for this embedding. Use the same $\xi$ for both factors below. Put

$$
D=\operatorname{diag}(U_\iota,\gamma(\xi) I_{n'}),\quad
D'=\operatorname{diag}(U_{\bar\iota},\gamma(\xi) I_{n'}),\quad
M_\iota=\iota\big(\overline{D'}\,G_\xi D^\mathsf t\big).
$$

The entries are integral by the pairing assumption in the source. These are two clearing matrices and need not agree. For any finite set of primes $S$ take numbers

$$
0\le b_p\le\inf_{\iota\mid p}\nu_p(\det M_\iota),\qquad p\in S .
$$

Then the left side of (1) can be replaced by $\sum_{p\in S} b_p\log p$.

**Proof.** Write $B=\det G_1\ne0$. Apply `CovolumeLe.sumElim` and then `CovolumeLe.norm_map_det_gram_le` from the source to get $\log|\sigma B|\le c+n'b_{\rm short}$ for all automorphisms of $\mathbb C$. This second step matters. The automorphism need not commute with conjugation. The conjugated determinant is a mixed Gram determinant for $\sigma$ and $\operatorname{conj}\circ\sigma\circ\operatorname{conj}$, bounded by the geometric mean of the two ordinary Gram determinants by Cauchy–Schwarz on exterior powers. The basis change identity $\det G_\xi=Z(\xi)\det G_{\rm basis}$ gives

$$
B=\big(|\gamma(\xi)|^{2n'}\det G_\xi\big)
   \big(|\gamma(\xi)|^{-2}\big)^{n'} Z(1)/Z(\xi).
$$

The valuation of the first factor at $\iota$ is at least $b_p-2a_p$, setting $b_p=0$ outside $S$. Use the common multipliers of the [two height bounds][height] for the other factors, with the denominator multiplier raised to $n'$. Their product $H\ne0$ has all $\log|\sigma H|\le\alpha$. After multiplying by $H$ the two remaining factors together have valuation at least $-h_p$ with $h_p\ge0$ and $\alpha+\sum h_p\log p\le n'b_{\rm denom}+b_{\rm volume}$. Hence

$$
\nu_p(\iota(HB))\ge b_p-2a_p-h_p .
$$

The nonzero number $HB$ has bounded absolute value under **every** complex automorphism, so is algebraic. Otherwise map it to arbitrarily large transcendental elements by extending transcendence bases. Every finite-place embedding of its number field extends to an isomorphism of the indicated algebraically closed fields, by the same basis argument used in the height setup. The product formula applied to $HB$ bounds the sum of the displayed lower bounds times $\log p$ by $\alpha+c+n'b_{\rm short}$. This proves the claim. It also explains why using a favorable single embedding without justification would fail.

For a cleared matrix with Smith valuations $s_i$ the two-point loss at distance one is

$$
\log d-\log\sum_i p^{-\lambda s_i}.
$$

Its derivative at zero is $(\log p)\nu_p(\det M_\iota)/d$. Thus the refinement measures exactly the normalized first-order quantity in [Simultaneous adelic comparison, p. 14][sa], after multiplying back by $d$. This is a local matrix identity over a valued field. The entries transported by $\iota$ need not be algebraic over $\mathbb Q$. We do **not** apply the global tensor theorem to those entries. A lower bound for $b_p$ already comes from the rank defect modulo the maximal ideal **when the valuation is discrete with unit step one**. For ramified entries one must account for the step size or use the actual Smith valuations.

**Sharp checks.** With no completion or twist and the single vector $p$ in the ordinary one-dimensional lattice, take $U=1$. The original lower bound is zero, the new one is $2\log p$, equal to the log Gram determinant. For $1/p$ take $U=p$ and $\delta=\log p$. Now $c=-2\log p$, the cleared determinant is one, and (1) holds with equality. Omitting the index correction gives a false negative upper bound. Introducing extra clearing solely to enlarge $b_p$ also increases the cost. No positive residual has been established on the actual theta-lift families.

## B · Indistinguishable by every ordinary flattening

Take three sites at $0,1,2$ and an integer $b\ge1$. The four middle labels $X,Y,Z,W$ specify the four coefficient matrices in the following pencils. The other two sites index rows and columns.

$$
A_b=
\begin{pmatrix}X&0&0\\Y&bY&0\\0&Z&W\end{pmatrix},
\qquad
B_b=
\begin{pmatrix}X&0&0\\bY&Y&0\\0&Z&W\end{pmatrix}.
$$

The entries are rearranged. All three matrix flattenings have **all** nonzero Smith factors equal to one, with ranks $3,4,3$ respectively, for both tensors. Pick a unit coordinate unique to each slice to obtain a maximal minor of absolute value one. For the last leg use the entries $X,Z,W$ in successive columns. For the first use $X$, the unit $Y$, and $W$. Every prime thus sees the same complete matrix divisibility lists.

Yet $\det A_b=bXYW$ and $\det B_b=XYW$. With matrix substitutions of size $t$ the block determinants are $b^t\det X\det Y\det W$ and $\det X\det Y\det W$. This alone proves the normalized first-order gap $(\log b)/3$ after summing primes, by [the determinant proof](determinants.md). There is also an exact prediction at every scale. Set $z=p^{-\lambda\nu_p(b)}$. The geometric values both equal $\log 9$, and

$$
e^{P_{p,\lambda}(B_b)}=9,\qquad
e^{P_{p,\lambda}(A_b)}=
\begin{cases}
4+4z+z^{-1},&1/2\le z\le1,\\
8,&0<z\le1/2 .
\end{cases}
\tag{2}
$$

**Proof.** For $B_b$ the wires of dimension three give the upper bound. Set $X=Y=W=1,Z=0$ by an integral contraction at the middle site. The output has unit determinant, proving the lower bound. Over the field with trivial valuation the same contraction works for both. For $A_b$ set $t=\max(z,1/2)$ and use row wire absolute weights raised to $\lambda$ of $(1,1,1/t)$ and column weights $(1,t,t)$. In the real weight convention of [line.md, (4)](line.md) these are exponentials of minus the costs. Their products cover all nonzero entries. Thus the price is at most $\log((2+1/t)(1+2t))$.

To check the matching certificate, the probabilities on the two bonds are $(t,t,1)/(1+2t)$ and $(1,t,t)/(1+2t)$. Order by probability when applying the lemma. The original endpoint maps are identities, normalized on their physical sides, so their residue tests have full rank. The middle tight matrices correspond to the same pencil with $b$ replaced by a unit $\eta$ when $z\ge1/2$ and by zero otherwise. For any row-test subspace let $I$ be the set of row coordinates occurring in it. The output span under the transposed tight matrices is the sum of the following spaces for indices in $I$.

| Row | Output span | Unnormalized row weight |
|---|---|---|
| 1 | $\langle e_1\rangle$ | $t$ |
| 2 | $\langle e_1+\eta e_2\rangle$ | $t$ |
| 3 | $\langle e_2,e_3\rangle$ | $1$ |

The input minimum is at most the sum of the row weights in $I$. If $\eta\ne0$, the maximum weights of the output for single rows are $1,1,2t$, for pairs $1+t,1+2t,1+2t$, and for all rows $1+2t$. Each suffices. If $\eta=0$ then $t=1/2$ and only the pair of first two rows loses weight, dropping to $1=2t$. This proves (7) of the line argument and hence equality. In particular at $p=2,b=2,\lambda=1$ the prices are $\log 8$ and $\log9$. The exponentiated prices are $8$ and $9$. Both tensors have the same flattening ranks.

**Why allow matrices as readings?** The three-dimensional alternating pencil
$$
\begin{pmatrix}0&X&Y\\-X&0&Z\\-Y&-Z&0\end{pmatrix}
$$
has zero determinant for every scalar substitution. Taking $X=I_2$, $Y=E_{12}$, $Z=E_{21}$ gives determinant $-1$ by elimination with the upper left two blocks. This is a standard noncommutative rank phenomenon. It is an independent guard against replacing the matrix blow-up step by scalar evaluations.

## C · A function-field test suggested by both accounts

Alpöge [mentions Mason–Stothers on December 18][dec18]. OpenAI's [abc manuscript, p. 3][abc] explicitly uses the same model. Here is a test of what changes if the entries become matrices.

Take three invertible $r$ by $r$ matrices $F+G=H$ over the function field of a smooth projective complex curve of genus $g$. They are invertible over the field, so specializations may be singular. Form the block determinant
$$
\mathcal W=\det\begin{pmatrix}F&G\\dF&dG\end{pmatrix}
$$
using ordinary products of coefficients of differentials in a local parameter, with the factor $(dt)^{\otimes r}$ restored. Assume $\mathcal W$ is not identically zero. Replacing the pair by any two of the three changes this rational $r$-differential only by a sign, by constant block column operations.

At a point $v$ write $a_X=\operatorname{ord}_v\det X$ for $X=F,G,H$. Omit one matrix of **smallest** $a_X$ and denote the others by $X,Y$. For the matrix of differentials

$$
D_{XY}=dY\,Y^{-1}-dX\,X^{-1}
$$

use a local parameter to take the Smith exponents $s_i(v)$ of its coefficient matrix. They may be negative. A parameter change multiplies by a unit. Write $b_v=\sum_i(-s_i(v))_+$ and $c_v=\sum_i(s_i(v))_+$. These measure poles and zeros with multiplicity. For the projective height of the determinant triple we obtain

$$
\boxed{\displaystyle
-\sum_v\min(a_F,a_G,a_H)=r(2g-2)+\sum_v(b_v-c_v).}
\tag{3}
$$

Indeed block elimination gives $\mathcal W=\pm\det X\det Y\det D_{XY}$. Sum orders over the curve, using that a nonzero rational $r$-differential has degree $r(2g-2)$ and each nonzero determinant function has divisor of degree zero. Ties in the omitted matrix leave $b_v-c_v$ unchanged. Keeping only poles gives an upper bound. The local values $b_v,c_v$ can also be read as the negative orders of the minimum-valued minors of **all sizes**, including the empty minor, of $D_{XY}$ and its inverse respectively. This is the ordinary elementary-divisor calculation. It does not need a global tensor theorem.

For scalars on the projective line, take pairwise coprime nonzero polynomials $f+g=h$ with at least one nonconstant. The ratio is nonconstant, so $\mathcal W\ne0$ in characteristic zero. The height is the maximum degree. After dividing by a common local factor, at most one of the three values can vanish. If one vanishes, the selected pair contains it and a unit, so the logarithmic derivative of their ratio has a simple pole. Otherwise there is no pole. There is at most one additional such point at infinity. Dropping the $c_v$ therefore gives exactly the classical bound
$$
\max(\deg f,\deg g,\deg h)\le\#\{\text{distinct finite roots of }fgh\}-1.
$$
This recovers a known result as a calibration. Applied to $f=t^n,g=1-t^n,h=1$ it is sharp. In characteristic $p$, $t^p,1-t^p,1$ has zero differential and violates the naive bound. Nonvanishing matters.

**Failure of a determinant-root count.** Even over $\mathbb C$, for $m\ge2$ set

$$
F=\begin{pmatrix}
t&-t^2-t^m+t^{m+1}\\
1&-t+t^m
\end{pmatrix},
\qquad G=I-F,\qquad H=I.
$$

Then $\det F=t^m$, $\det G=\det H=1$, and $\det(F')=m t^{m-1}-1\ne0$. Thus the height is $m$, with just one finite determinant root and at most infinity in addition. No fixed bound in terms of that count and the matrix size alone is possible. At zero take $X=F,Y=I$. The determinant of $D_{XY}$ has order $-m$ and the inverse is regular because $F'$ is invertible there. Hence $b_0=m$. A repeated pole can store all the missing information. The calculation concerns polynomials. It supplies no bound for integer abc.

[tw]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/TwistedLattice.lean#L441-L516
[height]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Reduction/Lattices/Heights.lean#L28-L52
[sa]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf
[abc]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/paper.pdf
[dec18]: https://x.com/__alpoge__/status/2134034224642773475
