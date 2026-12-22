# V88 · What follows for a common choice?

[Order theorem](ordercut.md) · [Proof](orderproof.md) · [Earlier full-margin criterion](order.md) · [Recovering a distribution from local means](readall.md)

## 1 · What is determined

Let $q_\mu(v,T)=\int P(T)\,d\mu_v$ on all pairs of a finite place and a nonzero integral placed tensor. Use the same rate and notation as (56). Let $E$ be the closed convex hull of these coordinate profiles for $\mu\in\mathcal C^0$ in the product topology. Each coordinate has a compact interval bound, so $E$ is compact. It corresponds to taking common mixtures of entire tuples and limits. It does not choose mixing weights separately for each place. With varying geometry the mixtures are formal profiles unless their admissibility has been established separately.

Formula (56) gives
$$
   \max_{q\in E} \sum_i n_{v_i} q(v_i,T_i)
       =\sum_i n_{v_i} u_i-L_{\mathcal C}(\Pi).
\tag{63}
$$
This determines the downward closed set
$$
  \mathcal D(E)=\{q_*:\exists q\in E,\quad q_*(v,T)\le q(v,T)
       \text{ for every }(v,T)\}.
$$
Indeed, test the left side of (63) against the corresponding sum for $q_*$. If domination by a single profile fails, compactness gives failure on finitely many coordinates. The finite-dimensional projection of $E$ plus the nonpositive orthant is closed and convex. Strict separation gives a nonnegative vector of coefficients with a strict advantage for $q_*$. Approximate these by nonnegative rationals and clear denominators, including the positive rational weights $n_v$. This gives one list contradicting the tests.

Conversely $\mathcal D(E)$ determines all numbers in (63). The maximal profiles of $\mathcal D(E)$ and $E$ coincide. Every element of $E$ lies below a maximal one by the finite intersection property for chains in $E$. Hence two sets of recovered numbers agree exactly when their maximal profiles agree. This last assertion concerns the **recovered limits**. Some of the original finite-stage bits could contain additional information about unpinned choices.

On normalized tuples an entire profile determines all the local marginal laws. To see the point, pad several tensors to a common support of positive width $b$ and evaluate $\mathbf 1\oplus aX$ for $|a|_v\to0$. Division of its mean by $b|a|_v^{\lambda/b}$ gives the exponential moment of $P(X)/b$ in the limit. Use products for all mixed moments under one local sample. Projection and the upper bounds put the vector in a compact box. Polynomial density and the Radon assumption identify the laws, as in [the earlier proof](readall.md). The ground field extension of the profile follows by clearing scalars. No joint coupling of samples at different primes can be read from these sums of marginal expectations.

**Consequences.** A singleton family of normalized laws is recovered entirely from the order tests. If the family is compact and convex at the fixed geometry, the maximal profiles correspond to actual tuples. If a candidate is maximal in the common ambient class of normalized profiles, the inequalities in (63) decide membership. For a general candidate they decide the existence of a single dominator. In scalar data a choice between 0 and 1 has the same positive-direction maximum as the singleton 1. This example does not assert existence of distinct comparable normalized arithmetic laws.

## 2 · One tuple satisfying the whole arithmetic estimate

Fix $H,\lambda$ and assume $\mathcal C$ compact and closed under common mixtures. Let $A(T)$ be an additive real budget for tensor products of nonzero integral inputs. Examples are the weighted infinite-place absolute-sum and Frobenius log budgets with factor $\lambda$. For any finite nonempty $I$ use one copy of $(v,T)$ for each $v\in I$, with the same auxiliary site and reference value $u_T$. Then the following are equivalent.

* A single $\mu\in\mathcal C^0$ satisfies
  $$
     \sum_{v\in I} n_v(H(T)-q_\mu(v,T))\le A(T)
       \quad\text{for all }T,I .
  $$
* Every such list passes the order criterion (59) with
  $$
     B=A(T)+\sum_{v\in I}n_v(u_T-H(T)).
  \tag{64}
  $$
  A negative $B$ means immediate failure.

Necessity is direct. For sufficiency take finitely many constraints, enlarge all their prime sets to their union $I$ and use the nonnegativity of the individual losses. If no single tuple works for this larger list, the compact convex vector of excesses over budgets misses the nonpositive orthant. Strict separation and rational approximation as above give nonnegative integer multiplicities with strictly positive minimum total excess. Take the tensor product of the corresponding inputs with these multiplicities. Additivity of individual prices, $H$ and $A$ contradicts the one-input test. Compactness gives a simultaneous tuple. This is the [earlier selection argument](binaryfamily.md) with a different observation replacing (45).

The budgets and $H$ in this consequence are supplied. For a given tuple with finite total loss on every integral tensor, its profile also gives $H(T)$ by averaging over the first $n$ rational primes with the local degree weights and dividing by $n$. The omitted quantity is a bounded partial loss divided by $n$. The same observation applies to (63) with fixed $H$ when there is a tuple of finite total loss for each input.

## 3 · Why this bears on the foundational comparison

An unpinned family may be much bigger than the normalized one. The order tests demand enough agreement across inputs and primes to recognize when a single normalized family meets the arithmetic bound. With the hypotheses of [completion](completion.md) and [the number-field argument](numberlaws.md), a family meeting the expected absolute-sum bound can in turn be kept as the finite laws of a simultaneous comparison. Those results have their own external inputs. The order calculation has no dependence on signed extraction.

What if we ask for **the same** member of two prescribed compact convex families, without assuming maximality? There is a crucial difference between (54) and asking whether some single rule ranks $X$ above $Y$. In the second experiment the two scores are subtracted before optimizing. This makes coefficients of either sign available. A natural next test is whether those stronger observations give an exact common-witness criterion even for nonmaximal members.
