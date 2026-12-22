# V88 · The same conversion with restrictions on which laws may be used together

[Input and normalization](binaryread.md) · [Estimates (40)–(42)](binaryproof.md)

## 1 · A constrained family at finitely many places

Let $\mathcal C$ be a nonempty compact family of tuples of Radon probabilities $\mu=(\mu_v)$ on the unpinned additive minorants $\mathcal M_v$ under the same $H,\lambda$. Use weak convergence of these probabilities. The family may impose arbitrary closed restrictions between the choices at different places. For a finite nonempty $I$ define
$$
 M_I(Y)=\max_{\mu\in\mathcal C}\sum_{v\in I} n_v\int P(Y)\,d\mu_v(P).
$$
Use one tuple for this entire sum. Write $\mathcal C_I^0$ for the subfamily supported on normalized prices at each $v\in I$. Such support is a closed constraint since the nonnegative continuous two-axis deficits must each have zero integral. For $Y_n$ of (36) put
$$
 E_{I,n}(T)=(1+2n)\left[\sum_{v\in I} n_v S_{v,n}(H(T))-M_I(Y_n)\right].
$$
Then, with minimum over an empty set interpreted as $+\infty$,
$$
 \boxed{\quad
 \sup_n E_{I,n}(T)=\lim_{n\to\infty} E_{I,n}(T)
 =\min_{\mu\in\mathcal C_I^0}
       \sum_{v\in I} n_v\left[H(T)-\int P(T)\,d\mu_v(P)\right].\quad}
\tag{43}
$$

For a fixed tuple of normalized laws there is no selection on either side. For the unrestricted family one recovers the independent pointwise maxima. These are two special cases of the same identity. For a restricted family the optimum can depend on $T$.

**Proof.** $E_{I,n}$ is the minimum over $\mathcal C$ of the weighted integrals of $R_{v,n}$ from the proof of (38). A normalized tuple gives the upper bound at every $n$. Suppose along a subsequence realizing a finite liminf there are minimizing tuples with $E_{I,n}\le C$. Take a convergent subnet with limit $\nu\in\mathcal C$. For each $v\in I$ and fixed $N\ge1$ put $M=2h_N$. For any $L>0$ and all $n\ge\max(N,L/M)$,
$$
 \min(n d_n(P),L)\ge (L/M)d_N(P)
$$
by $0\le d_N\le M$ and monotonicity. Thus (42) gives $n_v\int d_N\,d\nu_v\le CM/L$. Let $L$ grow to conclude that $\nu\in\mathcal C_I^0$. This argument works even for moving probability distributions with very little mass on the bad prices.

Take $L$ larger than every $H(T)-\lambda\log N_v(T)$ for the selected places. In (42) discard $n d_n$ inside the minimum. The remaining integrand is the fixed continuous function $H(T)-P(T)$ multiplied by $\theta_{v,n}(L)\to1$. Pass to the subnet and sum the finitely many terms to get the matching lower bound. If no normalized tuple exists the liminf must be infinite. No convexity assumption was used for (43).

## 2 · When a single tuple works for all tensors and all places

Now take tuples over every finite place, compact in the product of weak topologies, and assume $\mathcal C$ is also closed under mixtures with the **same coefficients** on the entire tuple. Let $A(T)$ be an additive real budget for products of nonzero integral placed tensors. The main examples are $\lambda h_{1,\infty}(T)$ and $\lambda h_{2,\infty}(T)$, with the weighted sum of logs of the entrywise norms taken separately over the infinite embeddings. For this section do not substitute a presentation-dependent mass without verifying its product rule.

The single assertion
$$
 \exists\mu\in\mathcal C,\quad
 \mu\text{ normalized everywhere},\quad
 \sum_{v\in I} n_v\left[H(T)-\int P(T)\,d\mu_v(P)\right]\le A(T)
 \quad\text{for all }T,I
\tag{44}
$$
is equivalent to
$$
 \boxed{ E_{I,n}(T)\le A(T)\quad\text{for all }T,I,n. }
\tag{45}
$$
Use all finite nonempty sets $I$ and all nonzero integral tensors and placements. The empty-set bound follows by nonnegativity. The individual tuple optimized in (45) can vary with $T,I,n$ and need not be normalized.

Necessity follows at once from (43). For sufficiency, any finite list of constraints can use the union $I$ of their primes, enlarged by any other finite list where normalization is required. All local losses are nonnegative by integrality. By (43) the fiber $\mathcal C_I^0$ is nonempty. On a given finite list $T_j$ the vector of losses minus budgets ranges over a compact convex set. If it misses the nonpositive orthant, strict separation gives a nonnegative vector of coefficients with strictly positive minimum scalar product on the set. Compactness permits approximation by nonnegative rationals and clearing denominators. For the product of the $T_j$ with these integer multiplicities, individual price additivity and the budget rule contradict (43) and (45). Thus every finite list is feasible; closedness and compactness give one tuple for all lists. This uses common mixing only for the separation step.

## 3 · Source interpretation and limits

For the unrestricted family, $M_I$ is the sum of the tight AAC ground values in [the normalization at the given rate](bidirectional.md). The right side of (43) is the corresponding pointwise OpenAI finite comparison using the prescribed widths. For a singleton family of already chosen normalized laws, (44) is exactly the expected finite bound on that tuple. With the absolute-sum budget, the earlier [completion and preservation argument](synthesis.md) then applies under its stated external inputs. The present calculation does not use signed extraction or the selection of infinite-place laws.

This answers a question about **transferring optimized information and checking an estimate**. A positive answer on uncorrected product inequalities for the enlarged tensors alone does not provide (45). It uses the explicit baseline (37) and the original budget of $T$, and measures a much smaller residual. No claim is made that every homogeneous geometric functional passes it.
