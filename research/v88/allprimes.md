# V88 · The slope is the geometry and the intercept is the loss

[Two binary summands](binaryread.md) · [Keeping laws together](binaryfamily.md) · [Formal scope and controls](binarychecks.md)

**Hand theorem.** A sequence fixed before seeing the number field or the input suffices. Each measurement uses the original tensor and two binary summands with four new endpoints. The locations and integer coefficient vary. There is only one weighted finite-place score per index. When the best normalized total loss is finite, the score after a universal subtraction has the expansion
$$
 \boxed{Z_n(T)=nH(T)-\mathcal L_*(T)+o(1).}
\tag{46}
$$
This distinguishes a coefficient of growth from a bounded arithmetic term. The dependence on $H$ and on the chosen family of local rules is in the readings. Neither $H(T)$ nor local values on $T$ are needed in the subtraction.

## 1 · A field-independent sequence

Fix $\lambda>0$. Write $p_i$ for the $i$th rational prime. For integer $n\ge1$ put
$$
 r_n=n^3,\quad h_n=2r_n\log 2,\quad b_n=2\sqrt2\,r_n,\quad k_n=1+2n,
$$
$$
 l_{p,n}=\max\left(0,\left\lceil
   \frac{n+b_n\log n-h_n}{\lambda\log p}\right\rceil\right),\quad
 s_n=\prod_{i=1}^{n}p_i^{l_{p_i,n}}.
$$
This time the radius is $r_n$ while the intended multiplier in (40) remains $n$. Define $Y_n$ by (36) with this coefficient and the two binary wires at radius $r_n$. The chosen $b_n$ is the actual width for every sufficiently large $n$ depending on the fixed input, and $n\ge H(T)$ eventually. At the early indices only use the formulas below as a sequence of numbers. The proof makes no early-index bound for this version.

Use $I_n$ consisting of **all** places over the first $n$ rational primes. Use the fixed compact family $\mathcal C$ and its joint maximum $M_{I_n}$ from [the family version](binaryfamily.md), with tuples on all finite places. Let $S_{p,n}$ be (37) with the parameters above and $c_{p,n}=\lambda l_{p,n}\log p$. The actual observable is
$$
 Z_n(T)=k_n\left[M_{I_n}(Y_n)-\sum_{i=1}^n S_{p_i,n}(0)\right].
\tag{47}
$$
No local degree appears in the second sum since $\sum_{v\mid p}n_v=1$. The sum inside $M_{I_n}$ uses the local degrees and is unnormalized by the number of rational primes. For fixed rate the additional integer has $O_\lambda(n^4\log(n+1))$ bits, by adding the individual rounding costs and using $p_n\le 2^n$ from Bertrand's postulate. In particular there is no bound here on the sizes of the *numbers* in the array or on the cost of a local optimization.

## 2 · Meaning of the intercept

Write $\mathcal C^0$ for the tuples supported on normalized prices at **every** finite place. For a nonzero integral placed input put
$$
 \mathcal L_*(T)=
 \min_{\mu\in\mathcal C^0}
 \sum_{v\ {\rm finite}} n_v\left(H(T)-\int P(T)\,d\mu_v(P)\right).
$$
All summands are nonnegative. The minimum exists as an extended value by compactness and lower semicontinuity. Use $+\infty$ when the fiber is empty. We claim in every case
$$
 \lim_n\big(nH(T)-Z_n(T)\big)=\mathcal L_*(T).
\tag{48}
$$
For finite loss this gives (46) and hence
$$
 H(T)=\lim_n Z_n(T)/n,\qquad
 \mathcal L_*(T)=\lim_n (Z_{2n}(T)-2Z_n(T)).
\tag{49}
$$
For infinite loss we assert (48) only. If $\mathcal C$ is the unrestricted independent family, the loss in this formula is the sum of the OpenAI normalized pointwise losses and $M_{I_n}$ uses the tight unpinned AAC values. With a singleton normalized family one gets the actual loss of the specified finite laws. For a general constrained family the optimizer on $T$ can depend on $T$. Common mixtures are needed only for a simultaneous conclusion like (44).

## 3 · Passing to all primes with no uniform tail assumption

Replace the baseline zero in (47) temporarily by $H_0=H(T)$. Denote the negative of that corrected expression by $E_n$. It is a minimum of weighted sums of the nonnegative residuals $R_{v,n}$ from [the binary proof](binaryproof.md) for all sufficiently large $n$. Every normalized tuple bounds it above by its total loss. To bound it from below, fix $j\ge1$ and define continuous functions on $\mathcal C$ by
$$
 f_j(\mu)=\sum_{v\in I_j}n_v\int (H_0-P(T))\,d\mu_v,\quad
 d_j(\mu)=\sum_{v\in I_j}n_v\int d_{r_j}(P)\,d\mu_v .
$$
Here $d_{r_j}(P)$ is the sum of the two log wire deficits at radius $j^3$. Both functions increase weakly with $j$. For any $0<s<1$ and all sufficiently large $n$,
$$
 E_n\ \ge\ s\min_{\mu\in\mathcal C}\big(f_j(\mu)+j d_j(\mu)\big).
\tag{50}
$$
Indeed at the fixed finitely many places of $I_j$ the quantity $H_0-P(T)+j d_{r_j}(P)$ has a common finite upper bound $L$ by projection. For $n\ge j$ it is at most $H_0-P(T)+n d_{r_n}(P)$. The right side in (42) therefore dominates the fixed quantity times $\theta_{v,n}(L)$. This factor tends to one since $(n+\lambda\log p+L)/b_n\to0$. Integrate before optimizing and drop the other nonnegative costs. This proves (50).

The increasing minima on the right, without $s$, tend to $\mathcal L_*$. To see this, any finite upper bound $C$ for all of them gives nested nonempty closed sets $f_j+j d_j\le C$. A point in their intersection has $d_j=0$ at every index by monotonicity and the increasing multiplier. Each integral of each nonnegative deficit is then zero. By the two-axis result the tuple is normalized at every place. The same point has total loss at most $C$. Conversely any normalized tuple provides upper bounds by its loss. Taking $s$ up to one proves convergence of $E_n$, also when the limit is infinite. No bound on tails uniform over the family is used.

## 4 · Why the baseline zero works

For large $n$ and $0\le x\le H_0$, the derivative from (41) satisfies
$$
 e^{-(n+\lambda\log p)/b_n}\le k_n S_{p,n}'(x)\le 1.
$$
Indeed $h_n+c_{p,n}=b_n\log n+n+\epsilon_{p,n}$ with $0\le\epsilon_{p,n}<\lambda\log p$ for these $n$. Thus
$$
 0\le nH_0-Z_n(T)-E_n
 \le \frac{nH_0(n+\lambda\log p_n)}{b_n}=O_{T,\lambda}(1/n).
$$
This is where one needs to control **all** the primes at the current stage, and why the radius was increased to $n^3$. It gives (48). The estimate is for the known baseline correction only. The convergence in (50) has no claimed uniform rate.

## 5 · Checks against overinterpretation

Taking independent maxima when the tuples are constrained can change the intercept. As a minimal illustration, a choice of two loss vectors $(0,1)$ and $(1,0)$ gives a minimum total of one even after convex mixing. Optimizing each coordinate separately would give zero. This is a scalar example about the order of quantifiers. It asserts no failure of a particular arithmetic witness.

Errors in the aggregated input readings must be $o(1/n)$ for the unaveraged intercept formula as stated. Only fixed nonzero integral inputs, fixed positive common rate and known relative degree weights are covered. This is an identification result for numerical data; positivity of the original product inequalities alone does not provide the readings.
