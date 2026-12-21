# V88 · Preserve the original finite laws in a simultaneous adelic comparison

**Status.** Hand theorem for review. The one-field completion criterion and [fixed rational laws](keptlaws.md) spell out the dependence on [Rodgers R1][r1] and [R2][r3]. The goal is to preserve more than the global geometry. We do not assume that independent constructions have already selected these same probabilities.

## 1 · Result

Let $H$ be a rational homogeneous geometry with given finite-place laws $\mu_p$ at price $\lambda>0$ satisfying [keptlaws (1)](keptlaws.md), even with the ordinary absolute sum. Choose **any** extension $h$ to the algebraic closure as in [R2 Propositions 4.3–4.5][r4]. Then a simultaneous comparison as in [R2 Theorem 3.3(c)][r3] can be obtained with these two prescriptions at once.

* The global values are $h$ on **all** algebraic arrays.
* On $\mathbb Q$ at the designated rate, the finite laws restricted to rational arrays are exactly the original $\mu_p$.

At any other rate $\lambda'$ take the laws obtained by spatial scaling of these samples as in R2 (3.2). This does not prescribe unrelated choices made at other rates. Equivariance under the stabilizer of $h$ is possible. On every finite Galois field the finite laws of this equivariant system are forced by [field laws](fieldlaws.md). No uniqueness of archimedean laws is deduced.

More generally, on any number field $K$ take a family of finite-place laws satisfying the **labelled criterion** [completion (2)](completion.md) for the restriction of $h$ to $K$. Then one can likewise retain these laws over $K$ throughout a simultaneous system, using equivariance only under automorphisms fixing $K$ and preserving $h$. The additional step from a bare absolute-sum estimate to that criterion was proved for $K=\mathbb Q$ in [keptlaws](keptlaws.md).

## 2 · Set up the field extension

Let $L/K$ be finite Galois. Write $h$ for its global geometry, $H=h|_K$, and use $J$ as in [field laws](fieldlaws.md). By taking no labels and bounding the residual by the Frobenius norm, the given labelled criterion implies [field laws (1)](fieldlaws.md). Lift the given finite laws to the family $\nu_w$ there. We prove [completion (2)](completion.md) on $L$ for **these laws**. Write $L^{K}_v,L^{L}_w$ for the expected limits of (1) of completion, always at the same rate. Write $c^{K}_u,c^{L}_z$ for the infinite residuals.

Start with an integral labelled tensor $T=T_0\otimes\prod_j D_{S_j}(l_j)$ over $L$, $\beta=\tfrac12\sum_j\log l_j$. It suffices to treat the case when every $\sigma\in J$ carries $T$ to itself up to local coordinate permutations preserving its labelled factorization up to reorderings. Indeed replace $T$ by $\bigotimes_{\sigma\in J}\sigma T$. The label bonus and the finite losses summed over all places above a finite list are multiplied by $|J|$ after taking expectations, by equivariance. The sum of the infinite residuals is at most $|J|$ times the original sum. Here $c_z(XY)\le c_z(X)+c_z(Y)$ by [R2 Lemma 2.1][r2] over the fixed field, and conjugation by $J$ permutes the infinite places preserving the relevant geometry. It suffices to consider the whole preimage of a finite list $I$ of places of $K$ since the losses on integral arrays are nonnegative.

For this $J$-symmetric input fix finite real $a_z>c^{L}_z(T)$ for each infinite $z$, with $\bar a=\sum_{z\mid\infty} n_z a_z$. By [common lengths and archimedean gluing](reverse.md) there are $Z_m$ over $L$ and $\delta>0$ for all large $m$ such that
$$
 h(Z_m)\le m(h(T)-\delta),\qquad
 \log N_z(T^m-Z_m)\le ma_z+O(1)\qquad(z\mid\infty).
\tag{1}
$$
This uses only one subtraction per embedding up to complex conjugation. There is also a uniform bound $h(\sigma Z_m)\le mB$ from the entry count of $T$ and its fixed width. Choose $0\ne b_m\in O_L$ with $\log|b_m|_z\le m(\bar a-a_z)+O(1)$ as in [field laws §4](fieldlaws.md). Only integrality is needed at finite places.

## 3 · One ground tensor with an exposed cheaper subtraction

Use the tensor $C$ of [field laws §4](fieldlaws.md), with gap $\gamma$ outside $J$, and scale its positions by $R\ge1$. Choose $c>0$ so that
$$
 c\gamma>B+\delta+1,\qquad
 c\gamma>h(\sigma T)+\lambda\max(0,-\log N_w(T))
 \quad(\sigma\notin J,\ w\text{ above }I).
\tag{2}
$$
Take $k=\lceil cm/R\rceil$ and use the same trace encoding for
$$
 U_m=\operatorname{Enc}(b_m T^m C_R^k),\qquad
 V_m=\operatorname{Enc}(b_m Z_m C_R^k).
$$
The tag positions are fixed for fixed $R$. The integral $K$-tensor $U_m$ still has the full displayed labels, contributing $m\beta$. Indeed their entries are rational, so they factor out of the trace with the same tag positions. There is no such requirement on $V_m$. Write $A_C=\max_{z\mid\infty}\log^+N_z(C)$. By (1), (2) and the tag formula over $L$,
$$
 \begin{aligned}
 H(U_m)&\ge m h(T)+kR h(C),\\
 H(V_m)&\le m(h(T)-\delta)+kR h(C)+O_R(1),\\
 \log N_u(U_m-V_m)&\le m\bar a+kA_C+O_R(1)
                  &&(u\mid\infty\text{ in }K).
 \end{aligned}
\tag{3}
$$
For the second line use (1) on $J$ and suppress all other terms by (2). For the third sum over the bounded number of extensions of an embedding. The log norm of $V_m$ at each such $u$ is at most $O_R(m)$ by (1), the bound on $b_m$ and the triangle inequality.

We need a bound on the residual of each **fixed** $U_m$. For sufficiently large $m$,
$$
 c^{K}_u(U_m)\le m\bar a+kA_C+O_R(\sqrt m).
\tag{4}
$$
To see this, expand $U_m^r=(V_m+(U_m-V_m))^r$. Use as subtraction all words with more than $r/\sqrt m$ letters $V_m$. The other letter has $H$ at most $H(U_m)+O_R(1)$ by (3). The retained subtraction therefore has a strict cost gap per copy of $U_m$ for large $m$, since its saving of order $\delta\sqrt m$ exceeds the fixed cost of grouping at most $2^r$ words. The remaining norm per copy in logarithms is bounded by the last line of (3) plus $O_R(\sqrt m)$, using the bound on $V_m$ on a fraction at most $1/\sqrt m$ of the slots. Zero letters are omitted. Let $r$ increase at fixed $m$. No uniform continuity in the alphabet is used.

## 4 · Lower bound on the losses of that same ground tensor

Fix $t\ge1$. For any $w$ over $I$, any dominated sample $Q$ there, and its restriction $P$, the proof of [field laws (5)](fieldlaws.md) with all positions scaled by $t$ gives
$$
 P(U_m;t y_{U})\le mQ(T;t y_T)+ktR h(C)+O_{R,t}(1).
$$
On $J$ use the permutations of $T$. Elsewhere the saving is $ktR\gamma$, covering $mt h(\sigma T)-m Q(T;t y_T)$ by the projection lower bound and (2). The scalar $b_m$ is integral. Thus the **same restriction** has
$$
 d_{v,t}(P,U_m)\ge m\,d_{w,t}(Q,T)-O_{R,t}(1).
$$
Integrate using the mixture of [field laws (2)](fieldlaws.md) and use monotonicity in $t$. Apply the assumed labelled criterion on $K$ to $U_m$, then (4). This gives
$$
 m\sum_{w\mid I} n_w\int d_{w,t}(Q,T)\,d\nu_w +m\beta
 \le m\bar a + k A_C+O_{R,t}(\sqrt m).
$$
Divide by $m$. Let $m\to\infty$ at fixed $R,t$, then $R\to\infty$, then $t\to\infty$, and decrease the exponents to the residuals. The conclusion is the required labelled criterion on $L$. In particular no $-\infty$ residual occurs. This argument did not require a separate extraction theorem on $L$.

## 5 · Compatibility of the comparison laws

By [completion](completion.md) one can now fill in the infinite places on each such $L$ keeping its prescribed lifts. The resulting comparison restricts to any subfield using the local-degree mixture. We use [R2 Lemma 5.3 and §5.3][r5] here. In particular uniform bounds on operations over the subfield continue to hold over the extension at the same geometric cost, so the operation requirement descends. For finite places the prescribed restriction to $K$ is recovered by (2) of field laws and density. Real places are handled by actual restriction from a totally imaginary overfield.

For any finite diagram of number fields, take one totally imaginary extension containing all of them and Galois over the prescribed $K$. Use the construction just given there and restrict to the diagram. The products of the mixture coefficients are the correct coefficients in towers. Use the compact spaces of laws and the closed constraints of [R2 §5.3][r5]. The additional prescription at each finite place of $K$ is the closed equality of measures under the continuous restriction map. Finite intersection therefore supplies the simultaneous system, including the prescribed finite marginals. Equivariance can be imposed by the same averaging argument as [R2 Corollary 5.4][r5] using only automorphisms fixing $K$ and preserving $h$, so the prescriptions survive. Spatial scaling yields the other rates.

For a finite Galois $L/K$ the image of this stabilizer in $\operatorname{Gal}(L/K)$ is all of $J$. Indeed extend an element of $J$ to the closure. The resulting conjugate of $h$ still agrees with $h$ on $L$. The ordinary Galois ambiguity argument of [localorbit](localorbit.md) over $L$, first on normal fields and then by compactness, corrects the extension by an automorphism fixing $L$. Thus the finite marginals on $L$ of any such equivariant system are the unique ones of [field laws](fieldlaws.md).

## 6 · Interpretation

A joint choice of local probabilities for arithmetic estimates is stronger data than any pointwise supremum. The transfer just proved fixes that stronger data whenever the starting rational estimates hold **in expectation for those laws**. It does not turn a collection of unrelated maximizers into a probability law. It does not say that the AAC and OpenAI derivations independently output the same global functional or the same probabilities. It leaves open whether every homogeneous geometry is arithmetic.

[r1]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/measured-subspaces/section-5-8.md
[r2]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-2.md
[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md
[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md
[r5]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-5.md
