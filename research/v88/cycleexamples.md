# V88 · Three matrices and two boundaries of the criterion

[Theorem](cycle.md) · [Proof](cycleproof.md) · [Formal checks](cyclechecks.md)

## 1 · Pairwise matches with no joint match

Work over $\mathbb Q$ at rate one. Assume a common homogeneous $H$ with a normalized finite price under it at each of 2 and 3. Use only these two places, or choose the same normalized prices elsewhere when available. Alongside the chosen normalized price at each prime, allow the unpinned price $P^0_v(T)=\log N_v(T)$, with maximum-entry norm. This is additive, is monotone under integral point maps, has the scalar rule, satisfies the ordinary sum bound by the nonarchimedean triangle inequality, and is dominated because $H\ge0$. This is an example in the **unpinned local** version. The entry-only choices are not claimed to give valid global arithmetic comparisons.

Let $x,y\in[0,1]$ be the mixture weights of the normalized prices at 2 and 3. Use the three compact convex families
$$
     \mathcal A:\ y=0,\qquad
     \mathcal B:\ x+y=1,\qquad
     \mathcal C:\ x=0.
$$
Every two have a common choice. There is no common choice for all three.

Here are just two sites at distance **three**, with
$$
    X_1=2\operatorname{diag}(1,2^9),\qquad
    X_2=\operatorname{diag}(1,6^9),\qquad
    X_3=4I_2 .
$$
The normalized price drop from $I_2$ to $\operatorname{diag}(1,p^9)$ at $p$ is $3\log(2/(1+p^{-3}))$. The entry-only drop is zero. Thus with
$$
     d_2=3\log(16/9),\qquad d_3=3\log(27/14)
$$
the finite differences (65) equal
$$
  \Delta(X_1,X_2)=d_3 y-\log2,\quad
  \Delta(X_2,X_3)=2\log2-d_2 x-d_3 y,\quad
  \Delta(X_3,X_1)=d_2 x-\log2 .
$$
The first is strictly negative on $\mathcal A$, the last on $\mathcal C$. The middle is strictly negative on $\mathcal B$ because both $(16/9)^3$ and $(27/14)^3$ exceed 4. The three arrays already give the finite comparison. [The integral presentations](tight.md) put the same cycle into three arrays with equal contributions at infinity, without changing these finite differences.

The distinction from two separately optimized values is concrete here. For any one of these families an extra normalized coordinate can only increase the price relative to the entry-only price, on **all** tensors. In particular allowing both choices at both primes or allowing only the normalized corner $(1,1)$ gives identical finite upper envelopes. Comparing under a single choice distinguishes the sets. For example $\Delta(X_1,X_2)$ is strictly positive at $(1,1)$ but negative at $(1,0)$.

## 2 · Why a common mixture need not give a common deterministic tuple

Using the same two choices at each place, let one family contain just $(0,0),(1,1)$ and the other contain just $(0,1),(1,0)$. They have no common deterministic member. Each has the same tuple of marginal laws after a half-half mixture. The sum of any relative comparison over the first two points equals its sum over the other two by linearity in the marginal laws. Thus there cannot be a strict opposing pair of the kind (66). The convexity premise or its explicit mixed conclusion is essential.

This example also explains why the argument is about a tuple of laws, with possible constraints on which tuples are admissible. It cannot determine a hidden joint probability of cross-place samples from these marginal expectations.

## 3 · Why the calibration hypothesis matters with variable data

Even at a fixed rate, a rule retaining only $\log N_v$ records no nontrivial wire length. Under any dominating geometry it gives the same function. The absolute-sum bound would fail at this place alone on an arbitrarily long binary wire, since the finite loss would grow linearly and the budget would be constant. That example is excluded by (70). It would be unjustified to use the parameter recovery argument on arbitrary unpinned data with no condition relating their large-scale evaluations to geometry.
