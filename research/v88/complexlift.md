# V88 · Extending a prescribed real price to complex coefficients

**Status.** Hand theorem for review. We use the additive selection and direct-sum arguments of [Rodgers R2 Lemmas 4.1–4.2][r4] and the pointwise compactness and disk argument of [R2 §5.2][r5]. The issue here is extension of a **given individual real price**. The ground field may have a real place and no complex price has to be chosen in advance.

## 1 · The local problem

Fix $\lambda>0$. Use an individual real archimedean log price $P$ with the algebraic rules in [R2 Definition 3.2(ii)][r3], including arbitrary placed formats, movement at distance times log alphabet size, and Euclidean operator norm at a site. Here $G(S)$ is half perimeter and
$$
 b(S)=G(S)+\lambda/2 .
$$
Use the scalar rule $\lambda\log |a|$, exact products and direct sums at width $b(S)$. Normalize the exponential to zero at zero. The end of §2 recovers continuity. No global geometry is needed yet.

**Claim.** There is an individual price $Q$ on complex tensors with these rules restricting to $P$. It can be taken to retain **every real linear operation bound with arbitrary additional legs** that holds for $P$. This means a bound $a$ on the increase for the given real matrix on all real arrays also holds on all complex arrays. Every extension has this property. There are at most two extensions and complex conjugation exchanges them if there are two. No identification of a price with its conjugate is assumed.

## 2 · Real and imaginary parts before additive selection

On a fixed finite nonempty set $S$, the ordinary sum bound holds at the common soft width
$$
 W=b(S)+|S|\lambda/2 .
$$
Indeed, the direct sum followed by folding $l$ inputs at each site costs at most $W\log l$ above their maximum, since each folding operator has norm $\sqrt l$. For the soft version fold with weights $\sqrt{t_i}$ on the blocks, $\sum t_i=1$, and scale the individual inputs by $t_i^{-|S|/2}$. The maps then have norm one. Set $t_i$ proportional to $e^{P(X_i)/W}$, omitting zero summands. This is the folding computation of R2 §5.2. Smaller supports can be padded to $S$.

For a complex tensor $Z$ define
$$
 f(Z)=\max\{P(\operatorname{Re}Z),P(\operatorname{Im}Z)\},\qquad
 p(Z)=\lim_{m\to\infty}\frac{f(Z^m)}m .
\tag{1}
$$
Products have $f(XZ)\le f(X)+f(Z)+W\log 2$ by the two-term real expansions. Projection to a largest coordinate gives $f(Z)\ge\lambda\log\max_i|Z_i|-\lambda\log\sqrt2$. Subadditivity after adding $W\log 2$ gives a finite limit off zero. Regrouping gives product subadditivity and exact powers for $p$. For a real array $Y$ one has exactly
$$
 f(YZ)=P(Y)+f(Z),\qquad p(YZ)=P(Y)+p(Z).
\tag{2}
$$
A complex scalar $c$ has $p(c)=\lambda\log|c|$ by bounding the largest component of $c^m$ between $|c|^m/\sqrt2$ and $|c|^m$. Use its inverse for the scalar equality on all arrays.

For a sum expand its powers into ordered words. Group words by counts. For a fixed number of summands, each word costs in $f$ at most the sum of the $f$-values of the individual powers plus a bounded number of $W\log 2$ product charges, by local permutations. For each fixed summand $Z_i$ and any $\epsilon>0$ its power of length $k$ has $f$-value at most $k(p(Z_i)+\epsilon)+O_\epsilon(1)$, including $k=0$. Within a type add $W$ times the log of its multiplicity. There are polynomially many types. The multinomial expansion and division by the power yield the ordinary soft sum bound at $W$ for $p$.

For a complex point matrix $M$, act on $Z^m$ by $M^{\otimes m}$. Its real and imaginary parts as real matrices both have operator norm at most $\|M\|^m$. The two terms in each real component of the result therefore cost in total at most
$$
 f(Z^m)+m\lambda\log\|M\|+W\log 2.
$$
This gives the point map bound for $p$. For any real linear operation with arbitrary extra legs and real uniform price increase at most $a$, act in the $m$ slots one at a time. The real and imaginary parts commute with the real operation. Intermediate factors are allowed as extra legs, so the resulting $p$-increase is at most $a$. The movement bound passes by observing that the dimensions in the power are raised to $m$.

Apply R2 Lemma 4.1 on $S$ to $p$, retaining (2), all the uniform real operation bounds and the movement comparisons. In the successive translations by auxiliary factors the other legs of a moved array can include all the auxiliary factors. Thus each movement bound is preserved. The resulting product-additive minorant equals $P$ on real inputs. In particular every shared label has the specified $b$ on every subset. R2 Lemma 4.2 gives the direct sums on those subsets. This argument uses a common width for the selection, then recovers the smaller widths.

For arbitrary sites use compactness on the product of coordinate intervals. On each fixed nonzero format projection bounds the price below by $\lambda\log\max |Z_i|$. Using the recovered direct sums and folding on just that format bounds it above by that quantity plus $W$ times log entry count with $W$ for the actual sites. Every finite list of constraints fits on one finite set. The ordinary soft sum bound gives
$$
 |e^{Q(X)/W}-e^{Q(Y)/W}|\le e^{Q(X-Y)/W}
 \le C\max_i|X_i-Y_i|^{\lambda/W}.
$$
Hence coefficient continuity holds, also at zero in the exponential convention. Plurisubharmonicity follows by [R2 §5.2][r5]. In brief, average powers of a polynomial tensor along sufficiently many roots of unity to retain the constant term. The ordinary sum loss is logarithmic in the power, giving the maximum principle. Approximate a holomorphic disk by polynomials and subtract the real part of any holomorphic scalar function by scalar multiplication with its negative exponential divided in the exponent by $\lambda$. Continuous truncations of the boundary log price admit trigonometric polynomial majorants arbitrarily close in the uniform norm. Harmonic extension and the maximum principle yield the submean inequality after decreasing the truncation floor. This supplies the complex price with all required properties.

## 3 · An exact two-evaluation formula

For a fixed complex $Z$ on nonempty $S$, with $s=|S|$, form the real array
$$
 E_S(Z)_{(i_x,j_x)_{x\in S}}
   = 2\operatorname{Re}\!\left(Z_{(i_x)}\,\mathrm i^{\sum_x j_x}\right),
   \qquad j_x\in\{0,1\}.
$$
Use this one tag per site for a whole tensor power. Over $\mathbb C$ the array is the tagged direct sum of $Z$ and $\overline Z$ followed at each site by
$$
 M=\begin{pmatrix}1&1\\ \mathrm i&-\mathrm i\end{pmatrix}.
$$
The matrix $M/\sqrt2$ is unitary. Its price effect is zero in both directions. Thus, writing $b=b(S)$, every extension of $P$ satisfies exactly
$$
 P(E_S(Z^m))=s\lambda\log\sqrt2+
 b\log\!\left(e^{mQ(Z)/b}+e^{mQ(\overline Z)/b}\right).
\tag{3}
$$
This includes a singleton support. For $Z\ne0$, put $a_m=\exp((P(E_S(Z^m))-s\lambda\log\sqrt2)/b)$. The unordered values $e^{Q(Z)/b}, e^{Q(\overline Z)/b}$ are
$$
 \frac{a_1\pm\sqrt{2a_2-a_1^2}}2 .
$$
The two real tests recover an unordered pair. They are **not** independent choices on different inputs. If $Q$ and $Q'$ both extend $P$, (3) implies their conjugation-orbit maxima agree on every tensor. A product separating the finitely many distinct functions as in [localorbit §2](localorbit.md) gives one common substitution. Thus $Q'=Q$ or $Q'=Q\circ\text{conjugation}$ everywhere. Real operation bounds commute with conjugation, proving the last extension assertion in §1. The equality $2a_2=a_1^2$ on all inputs is an exact criterion for a unique extension.

A real price is therefore the restriction of one complex-conjugacy orbit. This by itself does not give the uniform operation comparison for matrices with new algebraic coefficients. See [the trace argument](archoperation.md) for that step.

[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md
[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md
[r5]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-5.md
