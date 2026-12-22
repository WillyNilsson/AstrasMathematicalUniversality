# V88 · From ground inequalities to exact finite prices at the same budget

[Common displacement theorem](move.md) · [Proof](moveproof.md) · [Checks](movechecks.md)

**Scope.** This is a second route through the finite part of [the comparison](bidirectional.md), using integer separation and the wire criterion. It avoids the AAC spread theorem for passing from an unnormalized estimate to the normalized estimate at the same budget. It does not replace the stronger spread bounds on copied arrays, the arguments for changing the archimedean norm, or the selection of infinite-place laws.

## 1 · One budget

Use one number field $K$, homogeneous log geometry $H$ and positive $\lambda$. At finite places $v$ take relative degrees $n_v$, [unpinned additive minorants](minorants.md) and their maximum $p_v=p_{v,\lambda}$. Let $B_v$ denote the maximum with the prescribed direct sums, when it exists. For nonzero integral placed tensors let $A(T)$ be translation invariant, subadditive under ordered products, finite and nonnegative. Assume that for each of the two axes the binary wire $W_{R,i}$ has $A(W_{R,i})/R$ of lower limit zero at infinity. Examples are
$$
 A_q(T)=\sum_{z\mid\infty} n_z\log\|T\|_{q,z}\quad(q=1,2),\qquad
 A_{\rm h}(T)=\log\sum_j\max_{z\mid\infty}|T_j|_z .
$$
For each budget the statements below are equivalent. All tests are over **every** nonzero integral $T$ at every placement and every finite set $I$ of finite places.

1. $\sum_{v\in I} n_v(H(T)-p_v(T))\le\lambda A(T)$.
2. There is one tuple of probabilities $\mu_v$ on the unpinned spaces satisfying
$$
 \sum_{v\in I} n_v\left(H(T)-\int P(T)\,d\mu_v(P)\right)
 \le\lambda A(T).
\tag{86}
$$
3. There is such a tuple supported on normalized prices at every place.
4. Normalized prices exist at every finite place and statement 1 holds with $B_v$.

More precisely, starting with **any** tuple in 2 we can take a point in its common translation closure in 3. The same pointwise limiting map can be used on the entire feasible family. Thus already normalized components, deterministic components as point masses, and all closed relations stable under simultaneous translations survive in the sense of [§2 of the theorem](move.md). Deterministic components can change their values. An arbitrary preassigned unnormalized law cannot be claimed to remain unchanged.

## 2 · Selection and normalization

The unpinned spaces are nonempty compact spaces by [minorants §3](minorants.md). Use the product of their compact convex spaces of Radon probabilities. For any finite collection of constraints take as margins right side minus left side in (86). Their joint range is compact and convex. By [integer separation](lean/V88/Orthant.lean) it suffices to attain a nonnegative integer-weighted total for each vector of multiplicities.

Take the ordered product $T_*$ of the inputs with those multiplicities, and the union of the place sets. At each place in the union choose a minorant attaining $p_v(T_*)$ and use a point mass. Its value on the product is the sum of its individual values with multiplicity. On integral inputs the individual losses are nonnegative by domination. Hence omitting the losses at places absent from the respective tests only improves the total. The budget of the product is at most the sum of the budgets. Statement 1 gives exactly the desired inequality. For all zero multiplicities use any point. Compactness over finite lists proves 2.

The feasible family in 2 is closed and invariant under common translations. For each of its members, testing just one place and a wire gives
$$
 0\le 2R-d_{\mu_v}(-Re_i,Re_i)\le
      \frac{\lambda}{n_v\log2}A(W_{R,i}).
$$
Thus [the displacement theorem](move.md) applies, giving 3. Statement 3 implies 4 by maximizing at each place, and 4 implies 1 by inclusion. This argument never multiplies unrelated maximizing prices. In particular it does not require $p_v=B_v$ pointwise.

## 3 · Extra constraints and source interfaces

More generally use any compact space of choices acted on continuously by each displacement, with a family of continuous margins whose finite joint ranges are convex. Suppose their common nonnegative set is translation invariant and **only on that set** the wire hypothesis holds. Every finite nonnegative integer combination of margins being nonnegative somewhere is equivalent to feasibility with all wire defects zero. [Move.same_estimates](lean/V88/MoveProgram.lean) is the corresponding abstract theorem. Convexity is used only at the first selection. On a given nonconvex closed stable subfamily already known to be feasible the displacement step still applies.

For a homogeneous geometry coming from an AAC geodesic functional, [the ground tests](groundtests.md) and [the ground identification](bidirectional.md) give 1 with $A_{\rm h}$ from `ObeysLiouville`. The test on the ring of integers uses one sample for each nonzero coefficient tuple. The constants match because the prescribed valuation parameter is $\lambda\log p/e_v$ and its ideal weight divided by this parameter is $n_v/\lambda$. Balancing $u_mT^{\otimes m}$ by units as in [arithmetic §2](arithmetic.md) improves the house bound to $A_1$ on the **same chosen tuple**, since units are invisible to every finite sample. Indeed $A_{\rm h}(u_mT^{\otimes m})\le mA_1(T)+O_K(1)$. Divide by $m$ and pass to the limit. No spread hypothesis is used in this step.

At this point [the finite-law comparison](numberlaws.md), with its stated external extraction and selection inputs, applies to the normalized tuple. It changes $A_1$ to $A_2$ and permits an adelic completion. When starting with $A_2$, step 3 already keeps that bound directly. For the reverse translation from a general geometric price satisfying 1 to an actual AAC functional, the [separate two-error argument](bidirectional.md) is still needed. The compact action theorem alone supplies neither an auxiliary-ring interpretation nor an archimedean operation bound.
