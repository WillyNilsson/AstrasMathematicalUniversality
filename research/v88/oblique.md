# V88 · An improved geometric lower bound on every square lift

**Status.** Hand theorem for review. This strengthens the [three-bit bound](binarydual.md) and treats arbitrary alphabet sizes in [Eto v2, Theorem 7.13][eto]. The upper bound and the full four-bit result under modularity are from Eto. We use only the rational **preflat** rules, together with a condition on the array. Neither homogeneity nor modularity is assumed of the functional.

## 1 · The bound

Use natural logarithms. Let $T$ be a four-leg tensor over $\mathbb Q$ at $a,a',b,b'$ with alphabets $q,q,d,d$, respectively, where $q,d\ge2$. Assume the matrix from $(a',b)$ to $(a,b')$ has all the [successive inverses and block transposes](tower.md). Put
$$
 X=(a-a')\log q,\qquad Y=(b'-b)\log d,\qquad
 \rho=\frac{d-\sqrt{d^2-4}}2,\qquad \alpha_d=\frac{\rho}{d}.
$$
Then every preflat satisfies
$$
 \boxed{F(T)\ \ge\ \alpha_d\|X\|+\|(1-\alpha_d)X+Y\|.}
\tag{1}
$$
This strengthens the rank estimate $\|X+Y\|$ from this cut by the triangle inequality. If the two directions are nonparallel the improvement is strict. Changing a sign or exchanging roles requires checking the corresponding iteration. All orientations work if the array reduces to two independent crossing wires modulo a prime. In that case take the best of both signs and both choices of the remote pair.

In particular, at the square with the four vertices at distance one from the center, $q=d$, and $T$ integral congruent modulo two to $X_q$ of [Eto §7][eto],
$$
 \boxed{
 2\big(\alpha_q+\sqrt{1+(1-\alpha_q)^2}\big)\log q
 \ \le\ F(T)\ \le\ 4\log q .}
\tag{2}
$$
For $q=2$ this gives **$1+\sqrt5$ bits**, approximately $3.2361$. The rank argument gives $2\sqrt2$ bits, approximately $2.8284$. This still leaves $3-\sqrt5$ bits to the modular answer. For $q=3,4,8$ the new coefficients of $\log q$ are about $2.9091,2.8693,2.8378$, respectively. They approach $2\sqrt2$ as $q$ grows. There is no uniform positive improvement as a fraction of $\log q$ from this formula.

## 2 · Keep the horizontal separation in the rank bound

Choose any unit vector $v$. Place the two vertical terminals at $-Rv$ and $Rv$ with the other two terminals fixed. No change of coordinates of the functional is required. Write $F_R$ for this placement, and use the operators $S_m$ and dimensions $r_m$ of [the adjacent-pair quotients](tower.md). Set
$$
 e_m=\lim_{R\to\infty}\big(F_R(S_m)-2R\log r_m\big),\quad
 c=v\cdot X,\qquad A=\|X\|.
$$
The limit exists by movement along the rays. The full matrix of $S_m$ is invertible. Move $a$ to $Rv$ and $a'$ to $-Rv$ with $q$-wires. This gives
$$
 F_R(S_m)\ \ge\ 2R\log(qr_m)-
    (\|Rv-a\|+\|-Rv-a'\|)\log q .
$$
For fixed $z$ one has $\|Rv-z\|=R-v\cdot z+o(1)$ by rationalizing the difference of the two norms. It follows that
$$
 e_m\ge c,\qquad e_0=A .
\tag{3}
$$
Every limit is finite by supplying all four legs from the origin. The term $c$ is the part lost by moving the distant terminals exactly perpendicular to the horizontal pair.

## 3 · Why tilting preserves the block argument

For any **fixed** $z$ the total cost per unit log dimension of the pair of wires from $z$ to the distant terminals satisfies
$$
 \|Rv-z\|+\|-Rv-z\|-2R\ \longrightarrow\ 0.
\tag{4}
$$
Thus the operation at $a'$ in [transverse §2](transverse.md) still gives $e(S_m\star T_{m+1})\le e_m$. Copying a common vertical word to $a$ and $a'$ in [transverse §3](transverse.md) still costs $o(1)$ times its log alphabet per copy. The version using two ordinary wires suffices. For each fixed $R$ take the word-type limit first, then increase $R$ at fixed $m$. The common triangular blocks have sizes $r_{m-1},r_{m+1}$ summing to $d r_m$. Hence
$$
 d r_m e_m\ \ge\ r_{m-1}e_{m-1}+r_{m+1}e_{m+1}.
\tag{5}
$$
This uses the entire operator product, including its action on the relation subspace. Replacing the product by separate rank tests would miss this inequality.

## 4 · Scalar comparison

Put $h_m=r_m(e_m-c)$. By (3) it is nonnegative. The dimension identity and (5) imply
$$
 d h_m\ge h_{m-1}+h_{m+1}.
$$
We claim $h_1\ge\rho h_0$. Indeed $0<\rho\le1$ and $\rho(d-\rho)=1$. If $u_0<0$ for $u_m=h_{m+1}-\rho h_m$, then
$$
 u_m\le(d-\rho)u_{m-1}\le u_{m-1}<0
$$
inductively. Since $h_m\ge0$, this gives $h_{m+1}\le h_m+u_0$ forever, a contradiction. Substituting $r_0=1$, $r_1=d$ yields
$$
 e_1\ \ge\ \alpha_d A+(1-\alpha_d)c .
\tag{6}
$$
At finite depth $N\ge2$ the same assertion holds with $\alpha=r_{N-2}/(d r_{N-1})$. Indeed $h_N\le r_{N-1}h_1-r_{N-2}h_0$ by expanding the nonnegative defects $d h_m-h_{m-1}-h_{m+1}$ with coefficients $r_{N-1-m}$. For $d=2$ this gives $\alpha=(N-1)/(2N)$. A fixed finite number of inverse tests already gives a strict improvement for nonparallel directions.

## 5 · Return to the original sites

Move $b$ to $-Rv$ and $b'$ to $Rv$. Their movement cost is
$$
 (\|-Rv-b\|+\|Rv-b'\|)\log d
 =2R\log d-v\cdot Y+o(1).
$$
Consequently $F(T)\ge e_1+v\cdot Y$. Insert (6) and choose $v$ parallel and in the direction of $(1-\alpha_d)X+Y$, taking any unit vector if the sum vanishes. This proves (1).

For the binary square with $a=(-1,0),a'=(1,0),b=(0,-1),b'=(0,1)$ the choice is $v=(-1,2)/\sqrt5$. Both projections have positive sign. For the upper bound in (2) supply the four wires from the center as in Eto Theorem 7.7. Strict improvement over the best rank bound on the square follows from $0<\alpha_q<1$ and the strict triangle inequality for nonparallel vectors.

## 6 · What is still missing

For any fixed $v$, equality in (6) is allowed by the scalar recurrence. Set $h_m=\rho^m(A-c)$. This is a sequence of numbers satisfying the bounds and all equalities in §4. It does not produce operators or a preflat. New information beyond that single recurrence is needed to attain four or to construct a counterexample. In particular (2) cannot justify an arithmetic estimate for every geometric functional.

[eto]: https://hexagonmath.org/pdf/2612.04265v2#page=35
[example]: https://hexagonmath.org/pdf/2612.04265v2#page=36
