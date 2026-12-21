# V88 · What if each full-record test has a different optimizer?

[Statement](record.md) · [Earlier selection theorem](order.md) · [Full margins and exposure](expose.md)

Fix a nonempty compact family $\mathcal C$ of valid comparisons as in [expose](expose.md) on one number field and at one rate. Evaluation of $H$ and of expected local values at any fixed ground input is continuous, so each partial margin $A_m$ is continuous. The limit $A$ is upper semicontinuous. Consider
$$
 M_m(T)=\sup_{C\in\mathcal C} A_C(Y_m(T))-\lambda(m+1)\log C_m.
$$
This is optimization of **whole margins**. It does not choose a different comparison independently at each place.

## 1 · What is seen first, and what is seen next?

Write $h_*(T)=\max_C H_C(T)$. Then
$$
 \boxed{\quad h_*(T)=u+\lim_m M_m(T)/(m+1),\qquad
 \lim_m\big(2M_m(T)-M_{2m+1}(T)\big)
       =\max_{C:H_C(T)=h_*(T)} A_C(T).\quad}
\tag{1}
$$
In the constraint on the right, the geometric value is prescribed just on $T$.

Indeed set $d_C=h_*(T)-H_C(T)\ge0$. By [recordproof (2)](recordproof.md),
$$
 M_m(T)+(m+1)(u-h_*(T))
    =\max_C\{A_{C,m}(T)-(m+1)d_C\}+o(1)
$$
with uniform error. The functions in braces are continuous and decrease in $m$. Their limit is $-\infty$ when $d_C>0$, and $A_C(T)$ otherwise. Their maxima converge to the maximum of the limit by compactness. For instance, for any smaller number than the limit of maxima the closed superlevel sets are nested and nonempty. This argument needs no uniform decay of the prime tails of $A_{C,m}$. Now read off (1).

## 2 · When a single competitor follows

If the family has a fixed $H$, (1) recovers the full pointwise optimum $\max_C A_C(T)$ on every input. In particular let $C_0$ have this $H$ and rate. Assume the family is closed under mixing laws at fixed geometry as in [order](order.md). Then
$$
 A_{C_0}(Y_m(T))\le\max_{C\in\mathcal C} A_C(Y_m(T))
 \quad\text{for all }T,m
$$
if and only if a **single** $C\in\mathcal C$ dominates the expected prices of $C_0$ at every place on every tensor.

For the nontrivial direction add $(m+1)(u-H(T))-\lambda(m+1)\log C_m$ to both sides and use the limit in §1. This gives domination by the envelope of full margins. Apply the [simultaneous comparison theorem](order.md). The reverse direction follows by summing on the test arrays. One cannot infer equality of individual optimizing witnesses from pointwise optimization.

## 3 · Why the geometry constraint matters

There is a second, exact characterization for **two given valid comparisons**, even when their geometries are allowed to differ. At fixed rate, $A_{C_1}(Y_m(T))\le A_{C_2}(Y_m(T))$ for every $m,T$ implies $H_1(T)\le H_2(T)$ by (5) of [record](record.md). On inputs with equality of geometric values it also implies $A_1(T)\le A_2(T)$, by the corrected limits with the same linear term.

If we allow the broader stacks $G(\alpha,T)$ from [readall](readall.md), then
$$
 A_{C_1}(G(\alpha,T))\le A_{C_2}(G(\alpha,T))\ \text{for all }\alpha,T
 \quad\Longleftrightarrow\quad
 \mathbb E_1P_v(T)\le \mathbb E_2P_v(T)\ \text{for all }v,T .
$$
Use the single-place limits in one direction, and equality of the geometric values $u$ on these particular tests in the other. In contrast, ordering **all** margins requires equality of the geometries by [order §1](order.md). We make no assertion that a pair with a strict geometric inequality actually exists.
