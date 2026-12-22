# V88 · From an upper envelope to one simultaneous competitor

**Status.** Hand theorem for review. We compare complete comparisons on one number field at the same positive rate. All tests are over the number field. Use the usual weights and notation of [expose](expose.md) and [reconstruction](reconstruction.md).

## 1 · What pointwise domination really means

For individual comparisons $C_*,C$, the following are equivalent.

* $A_*(T)\le A_C(T)$ for every nonzero integral placed tensor.
* $H_*=H_C$ and for **each** place $v$, $\mathbb E_* P_v(T)\le\mathbb E_C P_v(T)$ on **every** nonzero $K$-tensor.

The backward direction is direct. In the forward direction apply [expose (2)](expose.md) with both a product of large primes and its reciprocal. Since $\phi_G$ increases strictly, the two limits force equality of the global values. Here is why the local differences cannot cancel.

Put $x=H_C(T)=H_*(T)$, after padding to positive width, and write $d_u=x+\lambda\log N_u(T)$. For either family $J$ and nonzero $a\in K$, the expected smoothed deficit
$$
 D_{J,u}(a)=
 \phi_{b_u}(d_u+\lambda\log |a|_u)
 -\mathbb E_J\phi_{b_u}(P_u(T)+\lambda\log |a|_u)
$$
is between zero and $d_u-\mathbb E_J P_u(T)$. The upper bounds are summable with weights $n_u$. The assumed comparison of margins for $U(a,T)$ is exactly
$$
 \sum_u n_u D_{*,u}(a)\ \ge\ \sum_u n_u D_{C,u}(a).
\tag{1}
$$
Enumerate the places and by weak approximation take $|a|_v\to\infty$ at the desired place, $|a|_u\to0$ at every other one, imposing the conditions on growing finite sets. The limits of the deficits are the original deficit at $v$ and zero elsewhere. Dominated convergence in (1) gives the desired order. By density, continuity and bounds this also holds on each nonzero local input.

## 2 · Meaning for joint distributions

This order of expected values over **all tensors** includes every increasing convex test on any finite vector of local log prices, with one sample used throughout the vector. Indeed any maximum of finitely many affine forms with nonnegative slopes is a uniform limit on the relevant compact box of expressions
$$
 \frac1k P_v\left(\bigoplus_j\bigoplus_{\ell=1}^{m_j}
        \bigotimes_i T_i^{n_{ij}}\right)-L.
$$
Use a common positive-width support. Approximate each slope by $n_{ij}/k$ with nonnegative integers. For intercepts $c_j$ take $L$ with $c_j+L\ge0$ and $m_j=\lceil e^{k(c_j+L)/b_v}\rceil$. The log-sum error is at most $b_v\log(2\,\#\{j\})/k$ in addition to rounding the slopes. Every finite increasing convex function on $\mathbb R^d$ is approximable on a compact box by such maxima. Use supporting affine functions, which have nonnegative slopes by monotonicity, and a finite subcover. The converse follows by testing the individual coordinates. We do not infer a coupling with coordinatewise domination of samples. Equality in both directions gives **equality of laws** by [reconstruction](reconstruction.md).

## 3 · One comparison can dominate a given candidate

Let $\mathcal C$ be the compact family of [expose](expose.md), now **closed under mixing laws at each fixed geometry**. This means using common mixing weights for families of laws, with no restriction that mixtures across different geometries be available. The full comparisons of R2 Definition 3.2 satisfy this assumption, as the arithmetic conditions are linear in the laws when the geometry is fixed. For any candidate full comparison $C_*$ at this rate,
$$
 \boxed{\quad
 (\forall T,\ A_*(T)\le\sup_{C\in\mathcal C} A_C(T))
 \quad\Longleftrightarrow\quad
 (\exists C\in\mathcal C,\ \forall T,\ A_*(T)\le A_C(T)).
 \quad}
\tag{2}
$$
The single competitor necessarily has the **same geometry** and dominates all the local means as in §1. It may have different laws.

Only the forward direction needs proof. By (5) of [expose](expose.md) restrict to the nonempty compact fiber $H_C=H_*$. On any finite list $T_1,\dots,T_d$ take the set of vectors in $\mathbb R^d$ lying coordinatewise below $(A_C(T_i))_i$ for some member of this fiber. It is closed by upper semicontinuity and compactness, convex by mixing and downward closed. If the target vector were outside, strict separation would give nonnegative real weights with a strict advantage for $C_*$. The margins are between zero and $\lambda h_2(T_i)$, so approximate the weights by nonnegative rationals and clear the denominator. This gives a **single product** of the $T_i$ with a strict advantage over the entire fiber, impossible. Each finite list therefore admits one competitor. Compactness and upper semicontinuity give a single one on all lists.

**Consequences.**

* Failure of any simultaneous match in this one-sided sense is witnessed by a **single integral tensor**. By taking powers and comparing to a shared bit one may express the strict gap using a rational threshold.
* Two such families have the same upper envelope if and only if each member on either side has a dominating member on the other. In particular they have exactly the same maximal comparisons. To see the last statement, compare back from any dominator and use maximality, then equality of laws. Maximal elements exist above any member by compactness applied to increasing chains. No one comparison maximizing all tensors is implied.
* If the target is maximal even in a common ambient family containing the competitors, membership in $\mathcal C$ is exactly the left side of (2). For a nonmaximal target a dominating member need not be the target itself. If mixing is forbidden, the argument only supplies a mixture within a fixed geometry.

The claim is about the **whole-margin envelope**. For raw individual local suprema one needs additional work even to impose the arithmetic inequalities. See [the variational formula](saturation.md).
