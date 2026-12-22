# V88 · Three quadratic changes suffice for stable recovery

[How to measure the difference](viewnorm.md) · [Explicit inverse](viewinverse.md) · [Why two never suffice for stability](viewlimit.md) · [What the coefficient field changes](viewfield.md) · [Verification](viewchecks.md)

**What is being recovered?** At each marked point the deficit measures the shortfall in the number of distinct primes relative to height. Think of a list of these deficits with one slot for each mark. A quadratic change of variable generally combines the information from two different positions into one slot. How many different such lists are needed to get the original back, allowing small errors?

### A specific answer

Take these three rational functions on the projective line.
$$
 f_0(z)=z+1/z,\qquad
 f_3(z)=(z-3)+1/(z-3),\qquad
 f_6(z)=(z-6)+1/(z-6).
$$
Every map sends its center and infinity to infinity. In each output list subtract $1/2$ at $-2$ and $2$ to remove the known ramification term. Each remaining entry is half the sum of the input masses in its fiber. A double root counts just once here.

* Any one of these lists can hide a difference entirely. For any **two** quadratic maps there are pairs of inputs whose outputs become arbitrarily close while their inputs stay a fixed distance apart.
* These **three** lists determine the original with a uniform guarantee. A total absolute error of $\epsilon$ across all three corrected lists changes the reconstructed list by at most $2\epsilon$ in total absolute error. This factor of two is optimal among all triples of degree-two maps.
* Even for the same two maps, exact uniqueness and stable recovery differ. The first two distinguish every deficit list over $\mathbb Q$ exactly. Over $\mathbb Q(\sqrt5)$ those two can lose an entire distinction. [The example](viewfield.md) identifies precisely when the extra ambiguity is possible.

These are **three lists**, each potentially infinite. The [four-by-four readings](readmarks.md) after further substitutions provide one way to measure such lists. We make no claim of recovery from three scalar measurements. The error in the lists is measured in $\ell^1$, which controls the **sum** of errors, not just the error in each slot separately.

## The general theorem

For a fixed number field $K$, let $\mu,\nu$ be two admissible global deficit lists, written as [geometric masses](changes.md) on $\mathbb P^1(\overline K)$. Their images under $f$ are $\mu_f,\nu_f$. Define $\|w\|_1=\sum_x|w(x)|$ with no factor of $1/2$. This gives exactly the sum of the absolute differences over closed points as well.

Fix $k\ge2$ nonnegative weights $w_1\ge w_2\ge\cdots\ge w_k$. Among all $k$-tuples of quadratic rational functions over $K$, the best possible constant $C$ in
$$
 \sum_{i=1}^k w_i\|\mu_{f_i}-\nu_{f_i}\|_1
 \ \ge\ C\|\mu-\nu\|_1
 \quad\text{for all }\mu,\nu
$$
is exactly
$$
 \boxed{C=\tfrac12\sum_{i=3}^k w_i.}
 \tag{13}
$$
In particular equal weights one give $(k-2)/2$. Every family $f_c(z)=(z-c)+1/(z-c)$ with rational centers at distances greater than two from each other attains the optimum. The same constant holds in the [metric defined directly by the rank tests](viewnorm.md). The [inverse](viewinverse.md) works even with mutually inconsistent supplied lists. A further [compatibility check](viewfield.md) is needed if one wants to certify a common arithmetic origin.

**Logical scope.** The lower estimate and the algorithm for the separated maps work for arbitrary summable signed differences with the given transformation law. The obstruction holds already for finite candidate profiles with the same local positions and zero speeds. Using fixed-field abc, [simultaneous realization](contactfull.md) makes these obstructions statements about actual sequences over $K$. The arithmetic law, this application and parts of the optimality argument are hand proofs for review. The [comparison build](viewchecks.md) formalizes the core recovery theorem, including infinite lists and the explicit triple. There is no claim of identification of the original proofs' full systems of tensor prices.
