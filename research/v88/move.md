# V88 · Keeping linked choices together during normalization

[Compact action proof](moveproof.md) · [Arithmetic estimates](moveprogram.md) · [Checks and handoff](movechecks.md)

Suppose two constructions already satisfy their estimates, and the way they agree is preserved when the observation points move together. We want exact wire values without breaking that agreement. It is enough for each choice to have arbitrarily small *relative* error on long wires, separately for each direction. The choices need not have their good lengths in common.

## 1 · What is given

For each component fix a homogeneous log geometry on a number field, a rate $\lambda>0$ and a nontrivial finite place. Use a probability law on its compact [space of additive minorants](minorants.md) in the pointwise topology. A point mass means one deterministic price. Let $X$ be any compact family of such tuples, with the product of weak topologies. One may also include joint laws if the action and all closed restrictions are imposed on these laws. We do not infer joint laws from marginals.

Use common displacements $a\in\mathbb R^2$. Component $i$ moves by $S_i a$ for a fixed invertible real linear map $S_i$. A displacement replaces a price $P(T;y)$ by $P(T;y+S_i a)$ and pushes the law forward. Assume $X$ is invariant under these moves. Write $\tau_a$ for the action on the whole tuple. For example $S_i=\lambda_i\,\mathrm{id}$ preserves the rate transport $P_\lambda(T;y)=\lambda P_1(T;y/\lambda)$. Each fixed displacement acts continuously.

For a component define $d_x(u,v)$ by taking the expected log price of the binary wire joining $u,v$, divided by $\log2$. Assume for **each** $x\in X$, component and coordinate direction $e$,
$$
 \liminf_{R\to\infty}\frac{2R-d_x(-Re,Re)}{R}=0 .
\tag{83}
$$
This follows from either arithmetic budget in [the application](moveprogram.md). Let $X_0$ be the tuples whose laws are supported on prices with all the plane label values prescribed. These prices are called normalized below.

## 2 · Result

There exists one map $P:X\to X$ with all of the following properties.

* $P x\in X_0$ for every $x$. If $x\in X_0$, then $P x=x$. In particular $P^2=P$.
* $P\tau_a=\tau_aP=P$ for every $a$.
* **One net** of common displacements converges pointwise on $X$ to $P$. Thus given any finite list of starting tuples and any neighborhoods of their respective images, one and the same actual shift puts them all in those neighborhoods.
* If $R\subset X^J$ is closed and $(\tau_a x_j)_{j\in J}\in R$ for every $a$, then $(P x_j)_{j\in J}\in R$. The index set $J$ is arbitrary.

This is a set-theoretic retraction. We do not assert continuity, measurability, canonicity, or convergence of a single sequence on all of $X$. Averaging is used to find shifts. The limiting points are limits of **individual shifts**.

Consequently any collection of closed restrictions invariant under common displacements is jointly feasible in $X$ if and only if it is jointly feasible in $X_0$. As examples, one may impose agreement of two laws on all translated inputs, a fixed relation under field restriction, weighted mixtures commuting with the moves, or a requirement that a component remain deterministic. The point-mass locus is closed by compactness, as are the loci of probabilities with at most a given finite number of atoms. Finite mixtures are preserved whenever the ingredients and mixture belong to $X$ and the same action is used. Already normalized components are retained even inside a tuple containing other components. For these conclusions the required relation must actually be closed and invariant for the stated action.

## 3 · What can be measured

For any continuous scalar reading $u$ on a nonempty $X$,
$$
 \boxed{\max_{x\in X_0}u(x)
  =\max_{x\in X}\inf_{a} u(\tau_a x)
  =\inf_{m\ge1,\ a_1,\ldots,a_m}
     \max_{x\in X}\frac1m\sum_{j=1}^m u(\tau_{a_j}x).}
\tag{84}
$$
The final list is fixed before maximizing. For a finite linear combination of expected prices of tensors, averages of translates with integer multiplicities can be read using ordered products, keeping each price sample the same across all factors. The middle term is a guarantee under **every** displacement. An isolated good value at the original position need not be such a guarantee.

The proof is [here](moveproof.md). The arithmetic use of (83) relies on [the two-axis criterion](anchors.md) and [translation invariance of each normalized sample](localorbit.md). The dynamical statements have [Lean proofs](movechecks.md) under their explicit hypotheses. This does not identify the two sources' actual choices.
