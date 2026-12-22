# V88 · The exact price of requiring the same laws for all tensors

**Status.** Hand theorem for review. Selection by products and separation is central to [OpenAI ADL §A9][adl] and [Rodgers R2 §5][r5]. We give an explicit optimization identity, its application to comparing arithmetic estimates, and a criterion for the obstruction to one deterministic maximizer. The identity itself uses no extraction or number-field lifting.

## 1 · Raw independent maxima and feasible margins

Work at a fixed field, geometry $H$ and positive rate. Let $v$ run over a specified collection of places. At each one take a nonempty compact space $\mathcal P_v$ of allowed functions. The coordinates $P(T)$ are continuous. Include all individual conditions desired, but leave the joint arithmetic inequalities for later. On nonzero integral placed tensors take continuous pointwise deficits
$$
 D_v(P,T)\ge0
$$
which add in $T$ under tensor products, and a real product-additive budget $U(T)$. All vanish on the unit. Fix positive weights $n_v$. Examples appear in §4. Write
$$
 A_\mu(T)=U(T)-\sum_v n_v\mathbb E_{\mu_v}D_v(P,T),
 \qquad
 B(T)=U(T)-\sum_v n_v\min_{P\in\mathcal P_v}D_v(P,T)
\tag{1}
$$
for arbitrary Radon probabilities on whole functions. Allow $-\infty$ in (1). The sums of deficits are defined by finite partial sums. The best **independent** answer $B$ can use a different local optimizer for each $T$. A feasible family has $A_\mu(T)\ge0$ simultaneously for every $T$.

**Theorem.** A feasible family exists if and only if $B(T)\ge0$ for every $T$. When this holds let $M(T)$ denote the best margin for $T$ among feasible families. It is attained. Then
$$
 \boxed{M(T)=\inf_{m\ge1,\ Z}\ \frac{B(T^m Z)}{m}.}
\tag{2}
$$
Here $Z$ is any nonzero integral placed tensor, including the unit. Products are ordered and may enlarge the support. Thus a gap between the raw answer and the feasible one has an exact certificate on **one auxiliary tensor and one power**. A negative answer to feasibility has a certificate on one tensor and finitely many places.

## 2 · Selection with simultaneous prescribed thresholds

Consider arbitrary finitely valued real requirements $A_\mu(T_i)\ge c_i$ indexed by a set $I$, allowing the same input to occur with different targets. These can be met simultaneously if and only if
$$
 B\big(\textstyle\bigotimes_i T_i^{k_i}\big)
       \ \ge\ \sum_i k_i c_i
\tag{3}
$$
for every finitely supported list of nonnegative integers $k_i$.

Necessity follows by product additivity. For sufficiency, each requirement is equivalent to all its finite-place truncations **of the sum of deficits**. These are closed constraints on the compact product of local probability spaces. If no family works, finitely many requirements with finitely many truncations already fail. Increase the truncations to one common finite set $J$. This keeps the failure since all deficits are nonnegative.

The corresponding vectors of truncated margins as $\mu$ varies form a compact convex subset of a finite-dimensional real space. It is disjoint from the closed upper orthant based at $(c_i)$. Strict separation gives a nonnegative vector of coefficients with the maximum weighted margin strictly below the weighted target. Approximate by nonnegative rationals and clear denominators. Boundedness for this **finite truncation** preserves the strict gap. The maximum for the resulting integers is precisely the truncated version of $B(\bigotimes_i T_i^{k_i})$, since minimizers at different places can be chosen independently. The untruncated value is no larger, contradicting (3).

Taking all thresholds zero proves the feasibility assertion. Now require zero on every input and an extra threshold $c$ on $T$. In (3), a positive multiplicity $m$ on this extra requirement gives $B(T^m Z)\ge mc$ and a zero multiplicity gives feasibility. This proves (2), including attainment by taking $c$ equal to the infimum. No exchange of a supremum with an infinite sum of signed quantities has been made.

## 3 · The deterministic obstruction

Assume feasibility.

* A given $T$ has $B(T)=M(T)$ exactly when $B(T^m Z)\ge mB(T)$ for all $m,Z$. Then one feasible family has every local law supported on the maximizers at $T$, since all gaps from the independent optima are nonnegative.
* For $T_1,\ldots,T_d$ one family attains all those raw answers exactly when $M(T_1\cdots T_d)=\sum_i B(T_i)$. A loss may come from incompatibility on the list itself or from the other arithmetic constraints.
* A single family attains **every** $B(T)$ if and only if $B$ is product-additive. The forward direction is immediate. For the reverse use (3) with $c_T=B(T)$. Every member of the support of each resulting local probability optimizes all coordinates simultaneously. Indeed each individual optimizer set is closed and of full measure, hence contains the support. Choosing any one support point at every place works deterministically and is feasible.

In particular if one local space has two inputs with disjoint sets of maximizers, the raw bound fails additivity on that pair and simultaneous attainment is impossible. Conversely a strict defect $B(X)+B(Y)-B(XY)>0$ is a sum of nonnegative local defects, so some place has such a pair. This is a criterion. We do not infer that the actual tensor price spaces exhibit such a defect.

## 4 · Arithmetic applications

Use $d_v(T)=H(T)+\lambda\log N_v(T)$ with the maximum-entry norm at finite places and Frobenius norm at infinity. Take $D_v=d_v-P_v$.

**All places.** Take the individual spaces of [R2 Definition 3.2][r3], including the uniform operation condition, and $U=\lambda h_2$ with $h_2=\sum_v n_v\log N_v$. Then (2) calculates the whole-margin envelope at prescribed geometry in [expose](expose.md), using independent local maxima alone. Compactness is as in that note, with $H$ now fixed.

**Finite places.** For $q=1,2$ take
$$
 U_q(T)=\lambda\left(h_{q,\infty}(T)+\sum_{v\ {\rm finite}} n_v\log N_v(T)\right),\qquad
 h_{q,\infty}(T)=\sum_{u\mid\infty} n_u\log\|T\|_{q,u}.
$$
Using the pinned whole-plane finite-place spaces gives
$$
 B_q(T)=\lambda h_{q,\infty}(T)+
       \sum_{v\ {\rm finite}}n_v\big(B_{v,\lambda}(T)-H(T)\big),
\tag{4}
$$
where $B_{v,\lambda}$ is the individual supremum in [anchors](anchors.md). Thus $B_2\ge0$ is the ERH finite-place comparison on this field. The system $B_1\ge0$ uses the absolute-sum allowance. Formula (2) calculates the exact retained margin under *all* constraints of the system, for each norm separately. With the unpinned spaces of [minorants](minorants.md), the same formula works on replacing the local maxima by $p_{v,\lambda}$. Changing spaces changes the problem.

Suppose now that $H$ is homogeneous and $B_1\ge0$ in the pinned setting. Under the dependencies of [the fixed-law theorem](numberlaws.md), the two sets of feasible finite laws coincide, including with the set of finite marginals of full comparisons. Since the budget difference is independent of the laws, we get the identity
$$
 \boxed{
 \inf_{m,Z}\frac{B_1(T^m Z)}m-
 \inf_{m,Z}\frac{B_2(T^m Z)}m
   = \lambda\big(h_{1,\infty}(T)-h_{2,\infty}(T)\big).
 }
\tag{5}
$$
In particular the loss $B_q(T)-M_q(T)$ from requiring one feasible family is the **same** for the two norms. The raw allowance changes and the best feasible margin changes by precisely the same amount. This conclusion about the optimizations uses the theorem retaining the **given finite laws**, beyond the equivalence of mere feasibility. It does not by itself identify any optimizers picked by independent constructions.

## 5 · A finite control

A one-place abstract example illustrates why the auxiliary tensor matters. Use a free product monoid on $X,Y$, take budget one on each generator, and two local choices with deficits $(0,2)$ and $(1,0)$. Both minima are zero, so $B(X)=B(Y)=1$. A mixture giving weight $t$ to the first choice has margins $(t,1-2t)$. Feasibility requires $t\le1/2$. Consequently $M(X)=1/2$, witnessed in (2) by $m=2$, $Z=Y$, as $B(X^2Y)=1$. The product $XY$ has raw margin one, strictly smaller than two. This example is not asserted to be an arithmetic tensor space.

[adl]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf
[r3]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-3.md
[r5]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-5.md
