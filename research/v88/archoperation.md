# V88 · Extending the uniform operation comparison at infinity

**Status.** Hand theorem for review. We use the [individual real-to-complex extension](complexlift.md), the trace of [Rodgers R2 §4][r4] and the pointwise requirements of [OpenAI ADL Theorem A.1][adl] in [R2 Definition 3.2][r3]. The goal is to preserve one specified archimedean price while adding matrices with new algebraic coefficients.

## 1 · What is assumed and what is extended

Let $L/K$ be a finite Galois extension of number fields, with group $\Gamma$ and $J$ the stabilizer of a homogeneous geometry $h$ over $L$. Put $H=h|_K$. Fix an infinite place $v$ of $K$. For $w\mid v$ use the natural embedding $K_v\to L_w$ of completions. A raw archimedean price has the local algebraic, continuity, movement and analytic rules in [complexlift](complexlift.md) at a fixed $\lambda>0$. It is a price on a completion. Call it compatible with the specified global geometry when the individual domination and uniform operation bounds in R2 Definition 3.2(iii)–(iv) hold on the specified field.

Let $P$ be a compatible price over $K_v$ with
$$
 \lim_{t\to\infty}t^{-1}P(X;ty)=H(X;y)
 \qquad(0\ne X\text{ over }K).
\tag{1}
$$
This calibration assumption will hold almost surely in [the law theorem](allplaces.md). No spatial homogeneity of $P$ is required.

**Theorem.** There is at least one pair $(w,Q)$ with $Q$ extending $P$ to $L_w$, compatible with $h$ and calibrated to $h$ on $L$. All compatible pairs extending this $P$ form one $J$-orbit. In particular (1) passes to a compatible extension at the new field. At a *prescribed* $w$, a raw extension always exists, and the precise extra condition is whether a conjugate fixing that place has slope $h$ in (2) below.

## 2 · Identifying the global geometry of a raw extension

Raw extension at a given $w$ is immediate when $K_v\to L_w$ is onto. In the case $\mathbb R\to\mathbb C$ use [complexlift](complexlift.md). Any two extensions at the same place differ by a substitution in its decomposition group $D_w$. Indeed this is trivial for identical completions. For $\mathbb R\to\mathbb C$ the two possibilities are exchanged by complex conjugation, realized by the nonidentity element of $D_w$. All raw extensions retain the given bounds for $K$-operations with arbitrary local inputs, by [complexlift §§2–3](complexlift.md).

For $0\ne Z$ over $L$, and fixed positions, we claim that
$$
 Q^\infty(Z;y)=\lim_{t\to\infty} Q(Z;ty)/t
 \quad\text{exists and}\quad Q^\infty=h\circ\sigma
 \quad\text{for one }\sigma\in\Gamma\text{ on all inputs}.
\tag{2}
$$
Take the trace encoding of [localorbit (1)](localorbit.md). On a fixed finite nonempty site set of positive width $G$ its tag matrix and inverse give, for $j=1,\ldots,|\Gamma|$,
$$
 \frac{P(\operatorname{Enc}(Z^j);ty)}t
 =\operatorname{soft}_{G+\lambda/(2t)}
       \left(j\,\frac{Q(\sigma Z;ty)}t:\sigma\in\Gamma\right)+O(1/t).
\tag{3}
$$
The error comes from finitely many fixed point operators, independently of $t$. All quantities in the soft sum remain bounded as $t$ increases by projection and the movement estimate from a common site. The left side tends to the global price of that encoding by (1). By the ordinary trace formula it is the soft sum of the $j h(\sigma Z;y)$ at width $G$.

Pass to any cluster vector of the list in (3). The first $|\Gamma|$ power sums after exponentiating at rate $1/G$ agree with those of the corresponding global list. Newton's identities determine the full multiset. Each component of the list is continuous in $t$ by movement, and all its cluster values belong to a fixed finite set. Such a bounded function has a limit, by the intermediate value theorem. At width zero one may adjoin a dummy site at positive distance or move to the common site, where the value is just $\lambda$ times log Euclidean norm. We now have limits on all inputs. Product additivity and the separating-product argument of [localorbit §2](localorbit.md) match the two orbits of functions, proving (2). In particular we did not assume convexity of an archimedean price in its positions.

Transport the place and price by an element of $\Gamma$ to make $Q^\infty=h$. If the individual domination already holds, this equality is forced by (2) and finiteness of the group, since $Q^\infty\le h$. Conversely we prove that equality suffices for compatibility. It will follow as in [localorbit §4](localorbit.md) that the compatible pairs form exactly one orbit of $J$.

## 3 · Pay for a linear operation by its coefficient tensor

For a linear operation $A$ over a number field between two placed formats, write $C_A$ for its array with the input indices and output indices at their designated positions. Its uniform increase for the **global** geometry is exactly $h(C_A)$. For the lower bound take the identity pairs at their own sites, one half as the input and one half as additional legs. They have value zero. Acting gives $C_A$. For the upper bound supply $C_A$ and contract matching input indices at each site. Extra legs of the original input are spectators. This also proves directly that a uniform geometric bound for a matrix over $K$ holds on every extension with matching geometry, as needed in [R2 Lemma 5.3][r5].

The same contraction at a finite place has norm at most one. At infinity it may have norm larger than one, and the Euclidean vector norm of $C_A$ may exceed the operator norm of $A$. We therefore transport the **operation** using its tensor, keeping its operator norm separately.

## 4 · Use the trace indices as outputs

Suppose now that $Q^\infty=h$. Fix a nonzero operation $A$ over $L$. Write $a=h(C_A)$ and let $Y=(A\otimes1)X\ne0$ for an arbitrary local input over $L_w$ with arbitrary extra legs. We prove
$$
 Q(Y)-Q(X)\le a+\lambda\log\|A\|_w.
\tag{4}
$$
Use a nonzero selector $C$ over $L$ with $h(C)-h(\sigma C)\ge\gamma>0$ for every $\sigma\notin J$ as in [field laws §4](fieldlaws.md). Take $c>0$ with $c\gamma>\max_\sigma h(\sigma C_A)+1$. For fixed $R\ge1$ let $C_R$ have the positions of $C$ multiplied by $R$, and let $k=\lceil cm/R\rceil$. Use a fixed common nonempty site set for the operation and selector, with dummy tags as needed.

Choose $a_m\in L$ with $1\le |a_m|_w\le2$ and $|a_m|_{w'}\le e^{-Dm}$ at all the other infinite places $w'$ above $v$. This is weak approximation, equivalently density by rational coordinates in a rational basis of $L$ at the infinite places. Take $D>0$ greater than every $\log(\|\sigma A\|_w/\|A\|_w)$. There is **no** integrality requirement on this scalar.

Define the $K$-operation $B_m$ by the array
$$
 C_{B_m}=\operatorname{Enc}\big(a_m (C_A)^m C_R^k\big).
$$
Its inputs are the $m$ old input lists. All helper indices and **all trace tags are output indices**, even at sites where $A$ has only inputs. By §3, global additivity and the tag formula,
$$
 \text{uniform increase of } B_m\text{ over } K
    =H(C_{B_m})\le ma+kR h(C)+O_R(1).
\tag{5}
$$
Indeed $J$ preserves the two global costs, and the loss $kR\gamma$ on every other conjugate covers the possible rise in the first factor.

View this operation locally over $L_w$. It is the sum, over $\sigma\in\Gamma$, of
$$
 (\sigma a_m)(\sigma A)^{\otimes m}
 \quad\text{with the independent outputs}\quad
 (\sigma C_R)^k\otimes\bigotimes_{x\in S}(\sigma e_j)_j .
$$
Here $e_j$ are the basis elements in the trace formula. At $\sigma\in D_w$ the operator norm of $\sigma A$ equals that of $A$ by isometry or conjugation. All other terms have the scalar suppression above. Appending a fixed vector as an independent output multiplies the Euclidean operator norm by its vector norm. Hence
$$
 \log\|B_m\|_v\le m\log\|A\|_w+kB+O_R(1),
 \qquad B=\max_\sigma\log^+ \|\sigma C\|_{2,w}.
\tag{6}
$$
The number $B$ does not depend on $R$. For a real matrix the norm after complexification is the original operator norm, by the decomposition into real and imaginary parts.

The price $Q$ retains the bound for $B_m$ supplied by $P$, so (5) and (6) apply to the $m$-fold input $X^m$, with the same arbitrary extra legs repeated. On the output apply the inverse tag matrix at each site and project the tags to the identity conjugate. These are point operations of fixed norm. The resulting array is $a_m Y^m C_R^k$. Its scalar contributes a nonnegative amount. Thus
$$
 mQ(Y)+k Q(C_R)\le mQ(X)+ma+kR h(C)
               +\lambda m\log\|A\|_w+\lambda k B+O_R(1).
$$
Divide by $m$ and send $m\to\infty$ at fixed $R$. The excess over the desired right side of (4) is at most
$$
 c\left(h(C)-Q(C_R)/R+\lambda B/R\right).
$$
By (2) and the chosen orientation this tends to zero as $R\to\infty$. This proves (4). The zero matrix and zero output are automatic. A column operation applied to the unit gives $Q(Z)\le h(Z)+\lambda\log\|Z\|_{2,w}$ on $L$-arrays, proving individual domination as well. This completes the proof of §1.

**Control.** For the $r$-dimensional identity, the coefficient tensor has Euclidean norm $\sqrt r$ but the operator has norm one. Replacing the operator by its coefficient vector in (6) could lose $\frac12\lambda\log r$ per copy. Treating the tags as independent outputs and suppressing other places is essential to the stated estimate.

[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md
[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md
[r5]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-5.md
[adl]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf#page=6
