# V88 · Every linear identity still leaves a gap

**Status.** Hand theorem for review, with [parts in Lean and direct checks](pairedchecks.md). This note tests the [finite reformulation of abc](markscale.md). The counterexamples lie **outside** the original family. They do not contradict an arithmetic estimate in either source.

## 1 · The experiment

Fix $m\ge2$ and let $T_m(a,b)$ denote the signed array of [the three-cut construction](marks.md) with $2m$ colors and degree $m$ on each leg. Put
$$
 D=\binom{2m}{m},\quad N=D^2,\qquad
 \mathcal L_m=\operatorname{span}_{\mathbb Q}
       \{T_m(a,b):a,b>0\text{ coprime integers}\}.
$$
Take one primitive integer array $X$ in this linear span. Regroup its four legs in all three ways. Write $R_J$ and $R_{J,p}$ for the rational and modular ranks, and $\Gamma_J$ for the gcd of the rank-$R_J$ minors of cut $J$. When $R_J>1$ define
$$
 h(X)=\max_J\frac{\log\Gamma_J}{m R_J},\qquad
 r(X)=\sum_J\frac{\sum_p\log p\,\log(R_J/R_{J,p})}{\log R_J}.
 \tag{1}
$$
This formulation uses no distinguished largest term. For the original arrays it gives another equivalent test for abc. Indeed $h\ge h_{n,3}$ and $h\le\log(4c)$ since the balanced two-by-two matrix in [the tail proof](marktail.md) has operator norm at most $2\sqrt c$. Its exterior power has norm at most $(4c)^m$. This only changes the harmless additive constant in the necessary direction of [the equivalence](markscale.md). Permuting the four legs preserves (1).

## 2 · What fails

**Theorem.** For every fixed $q>0$ and all sufficiently large $m$,
$$
 \sup_X\{h(X)-q\,r(X)\}=+\infty
$$
even subject to all the following restrictions together.

* $X\in\mathcal L_m$. It obeys every rational linear identity shared by the original arrays.
* All three rational ranks equal $N$, the maximum possible.
* Every coefficient which can be nonzero in the original family is nonzero.
* After one fixed permutation and harmless overall sign, the signs of **all** these coefficients agree with those of a positive primitive addition triple.

With no sign requirement, the factors ruled out by the construction grow at least exponentially in $m$. With the sign requirement they grow at least linearly. The same array simultaneously realizes the three cuts. The primes are not selected in advance in (1).

## 3 · Where the families separate

[One rank-one condition](wordline.md) on an explicit table selects the pure powers inside $\mathcal L_m$. In the nondegenerate primitive case these are exactly the original arrays up to overall sign and permuting the legs. It is a test by quadratic identities. A simple [sum of two boundary pairings](pairfail.md) already fails the proposed estimate for every exponent below two on the enlarged space.

[The simultaneous spectra](threespectra.md) explain what happens in the stronger examples. In one cut almost all dimensions vary with a single power of two. In the other two cuts only small-dimensional subspaces vary, despite full rational rank. A prime which divides a varying eigenvalue in one of these small spaces can decrease rank by only that many dimensions outside a fixed exceptional set. [The pencil construction](pencil.md) and [the sign-preserving variant](pencilsigns.md) turn this into the unbounded discrepancy above.

This establishes a limitation on any explanation by shared **linear** identities with rank and support data alone. It does not show that the particular quadratic equations are the only possible sufficient restriction. It also does not prove the height inequality from those equations. An independent proof must use a feature that is lost on passing to the larger family.
