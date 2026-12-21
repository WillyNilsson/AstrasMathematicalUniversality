# V88 · Fixing the finite-place probabilities over the original number field

**Status.** Hand theorem for review conditional on the [coefficient-field adaptation](extractionfield.md), the signed amplification in [R2 §3.3 and Lemma 6.4][r3], and the selection and restriction inputs of [completion](completion.md) and [lawtower](lawtower.md). The rational theorem [keptlaws](keptlaws.md) needs only the original rational extraction. This note addresses laws specified over the starting number field **before any averaging of conjugates**.

## 1 · What is equivalent

Fix one number field $K$, a homogeneous plane geometry $h$ over $K$, a price $\lambda>0$, and Radon probabilities $\mu_v$ on its dominated, whole-plane finite-place prices at that rate. Use relative local degrees $n_v$, usual absolute values extending those of $\mathbb Q$, and maximum entry norm at finite places. Define
$$
 A_q(T)=\sum_{z\mid\infty} n_z\log\|T\|_{q,z}.
$$
The following conditions on **this same family** are equivalent.

1. For all nonzero integral placed tensors $T$ and finite lists $I$ of distinct finite places,
   $$
   \sum_{v\in I} n_v\int(h(T)-P(T))\,d\mu_v(P)\le\lambda A_1(T).
   \tag{1}
   $$
2. The same inequalities hold with $A_2$.
3. [The labelled residual criterion](completion.md) holds.
4. Laws can be added at the infinite places to give the fixed-field comparison of [R2 Definition 3.2][r3], retaining every $\mu_v$.
5. The same prescriptions over $K$ can be met in a simultaneous system over number fields, fixing any one geometric extension to algebraic coefficients, as in [lawtower §1](lawtower.md).

Indeed 5 implies 4. Bounding the infinite contributions by the Frobenius upper estimates gives 2, which implies 1. Condition 3 implies 5 by [lawtower](lawtower.md). It remains to derive 3 from 1. By [completion](completion.md), 3 also follows directly from 4.

Here is the distinction between the two types of input. The inequalities defining 1 or 2 use an expectation over a whole local function on all tensors. Starting with a pointwise-supremum inequality on all products, the separation argument in [field laws §1](fieldlaws.md) supplies at least one such family. Once specified, **every** family passing (1) qualifies for the remaining conclusions. This makes no assertion about an arbitrary collection of optimizing prices chosen separately for different tensors. It also makes no assertion that all homogeneous geometries admit any such family.

## 2 · Keep simultaneous approximations at infinity

Use the notation of [keptlaws §§2–5](keptlaws.md), with $H$ replaced by $h$ as a function. Write $h_0=h(T)$ and take the product $T=T_0\otimes\prod_j D_{S_j}(l_j)$ with bonus $\beta$. At width zero a nonzero subtraction cannot be strictly cheaper. Apply the scalar product formula on an entry of $T_0$ and use $\|T\|_{2,z}=\|T_0\|_{2,z}e^\beta$ at every infinite place.

At positive width choose $a_z>c_z(T)$ at every infinite place and $U=T^m=E+Z$ **over $K$**, with
$$
 h(Z)\le m(h_0-\eta),\quad
 \|E\|_{2,z}\le 2 e^{ma_z},\quad
 \|Z\|_{2,z}\le 3e^{mA_z},\qquad A_z=\max(a_z,\log\|T\|_{2,z}).
\tag{2}
$$
This is [reverse §§3–4](reverse.md) with the Frobenius norms. Decrease $\eta>0$ to absorb the fixed sum loss. A fixed rational integer $b\ge1$ has $b^mE,b^mZ$ integral for all large $m$. Enlarge $I$ to contain all places over primes dividing $b$. For the given $v$ write $C_v=-\log|b|_v$.

## 3 · One contraction for every embedding

Use the translated cube of [keptlaws §3](keptlaws.md), with $M=(l+1)^q,B=l^q,D=\nu M,N=mD$, internal nodes as there, and one first occurrence per shared label. The gain proof of [R2 Lemma 6.3][r6] uses convexity and Minkowski additivity, so it applies to $K$ using the [field version of binary extraction](extractionfield.md). It gives the same unsigned selectors, using the singleton family $\{h\}$.

Let $r_\infty$ be the number of infinite places. For each of the $2^D$ substitution patterns $\omega$ in the $D$ slots, stack its normalized vectors **at every infinite embedding**, taking one representative of each complex pair. The summands are divided by $\prod_i\|\omega_i\|_{2,z}$ in their respective Hilbert spaces, omitting zero patterns. These divisions are for the second-moment argument alone. The conditional shifts of [R2 (3.7)][r3] are common to all these vectors. Applying the same estimate to their orthogonal sum multiplies the squared bound by at most $r_\infty$. Use [R2 Lemma 6.4][r6] on this **one** sum of real and complex spaces, for instance after regarding all of them as real Hilbert spaces. Recovery is an integer identity on the coefficients, so it works on the true tensor over $K$. As in keptlaws, select one signed contraction of true value at least $N(h_0-\epsilon)$. Its entries are integers. Simultaneously for all patterns and places,
$$
 \|C(\omega)\|_{2,z}
 \le \sqrt{r_\infty}\,2^{(B+D)/2} e^{-\beta m\nu B}
       \prod_i \|\omega_i\|_{2,z}.
\tag{3}
$$
The shifts and the signed rows cannot be selected separately by embedding. Only the analytical vectors have been normalized separately.

## 4 · The same finite losses

With $W$ the contracted sum of words having fewer than $\rho D$ letters $Z$ as in [keptlaws §4](keptlaws.md), the many-letter estimate and that proof's (7) hold verbatim with $C_v$. The coefficient field there enters only through ordinary $K$-linear restrictions for $h$, integral local matrices for $P$ and the denominator bound. Apply (1) to $b^N W$ at spatial dilation $t>0$. The finite terms of the scalar shift sum to $N\log b$ after normalization by $\lambda$ and weighting. This is the infinite shift too. Hence
$$
 \sum_{v\in I}n_v\int d_{v,t}(P,W)\,d\mu_v(P)\le A_1(W).
$$
For each infinite $z$, (2)–(3) give, with $r$ the entry count of $T$,
$$
 \frac{\log\|W\|_{1,z}}N\le
 a_z+\rho(A_z-a_z)-\beta B/M+
 \frac{\log 12}{m}+\frac{\log r_\infty}{2N}
       +\frac{M-B}{2M}\log r .
$$
Here $2^D$ bounds the number of patterns, the signed factor costs at most $2^D$, and the constants in (2) cost at most $3^D$. The final term comes from the number of exterior entries.

Take the weighted sum and the limits of [keptlaws §5](keptlaws.md) at fixed $t,\rho$, sending the extraction tolerance to zero before increasing $t$. We obtain
$$
 \sum_{v\in I} n_v\int
 \min\left(d_{v,t}(P,T),\frac{t\rho\eta}{2\lambda}-C_v\right)d\mu_v(P)
 \le\sum_{z\mid\infty}n_z(a_z+\rho(A_z-a_z))-\beta .
$$
Monotone convergence in $t$, followed by $\rho\downarrow0$ and decreasing the finite $a_z$ to the residuals, proves 3. No symmetry of the original $\mu_v$ under arithmetic conjugation was required.

## 5 · Reading this back into the starting definitions

For a fixed calibrated homogeneous AAC functional satisfying Liouville, [the absolute-sum comparison](arithmetic.md) and [the local identification](finite.md) allow the choice of finite laws as in (1). The same statement applies to any prescribed laws on AAC local functionals whose restrictions meet (1). Subject to the inputs above their field values survive the full comparison. In the reverse direction the finite components of a full comparison are admissible prices and meet (1). With an AAC global input, [finite §§4–6](finite.md) explains how to lift the prices back to the auxiliary ring. For a prescribed geometric input, see [bidirectional](bidirectional.md) for the return to AAC's global condition.

The theorem compares what can be chosen at a given rate and retained. It does not impose simultaneous equality to unrelated choices at every rate. It does not compare the solution of any downstream arithmetic problem. No priority claim is made for the conditional reductions.

[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md
[r6]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-6.md
