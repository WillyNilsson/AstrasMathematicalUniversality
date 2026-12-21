# V88 · The two blocks and the exact recovery error

[Statement](record.md) · [Finite-only variants](recordfinite.md) · [Recovery at a single place](readall.md)

## 1 · A uniform estimate for a row stack

At the fixed support put $G=W(\{a,y_i\})$, and let $s\ge1$ count the legs including the distinguished one. No issue arises if some sites coincide. Write
$$
 b_v=G+\tfrac\lambda2 1_{v\mid\infty},\qquad
 B_v=G+\tfrac{s\lambda}2 1_{v\mid\infty}.
$$
For two arrays $V,W$ with the other legs identical use $[V;W]$ for vertical stacking at the distinguished leg. For each price, with $p=P_v(V), q=P_v(W)$,
$$
 \max(p,q)\ \le P_v([V;W])\le
 \operatorname{soft}_{B_v}(p,q).
\tag{1}
$$
Here $\operatorname{soft}_B(p,q)=B\log(e^{p/B}+e^{q/B})$ at $B>0$, and the maximum at zero. The lower bound is projection. To see the upper bound take the ordinary **all-leg** direct sum. Keep the two blocks at the distinguished leg but fold together their copies of each other leg. At a finite place the folds are integral. The direct sum rule also works with repeated positions by grouping and copying block labels locally.

At infinity write $\alpha=e^{p/B_v}/(e^{p/B_v}+e^{q/B_v})$ and $\beta=1-\alpha$. Use folds with coefficients $\sqrt\alpha,\sqrt\beta$, each of operator norm one. Compensate on the two summands by the scalars $\alpha^{-(s-1)/2},\beta^{-(s-1)/2}$. The all-leg direct sum rule at $b_v$ now gives (1), since
$$
 e^{p/b_v}\alpha^{-(B_v-b_v)/b_v}
 =\alpha\,(e^{p/B_v}+e^{q/B_v})^{B_v/b_v}
$$
and similarly for $\beta$. The price rules are on the completions, so real square roots are available at both types of infinite places. For a finite upper bound $B\ge B_v$ with $B>0$, the cost above the second block is between zero and $B\exp((p-q)/B)$ by monotonicity of the soft sum and $\log(1+x)\le x$.

## 2 · Baseline and normalization

Use the notation of [record](record.md). The tensor $U$ is the product of identity wires, with
$$
 H(U)=u,\qquad P_v(U)=u_v=u+\tfrac\lambda2 1_{v\mid\infty}\log N .
$$
Every $T$ in this format is obtained from $U$ by a point map at $a$. The same holds for $Y_m$, which also projects onto $D_m^k U$. This gives the global price $u$. At finite places away from $D_m$ the two maps between $U$ and $Y_m$ are integral, so the finite price is exactly $u$. This includes the primes over factors of $C_m$. At every place projection gives $P_v(Y_m)\ge u_v+\lambda k\log|D_m|_v$. Thus $A(Y_m)\ge \lambda\log N/2$ by the product formula. Its sum has finite support and is bounded above by (1).

Let $S_m$ consist of the infinite places and the finite places over $D_m$, of total weight $m+1$. At each of these places
$$
 \log|C_m/D_m|_v\ge\log 2 .
$$
At a finite place over $p\mid D_m$ the ratio has absolute value $p$, including ramification with the chosen normalization. For the other places in $S_m$ use $C_m>2D_m$. Also
$$
 \sum_{v\in S_m} n_v\log|C_m|_v=\log C_m.
$$

## 3 · One uniform error for growing sets of primes

Fix any one nonzero entry $x$ of $T$. Then $P_v(T)\ge\lambda\log |x|_v$ by projection. Use the constants
$$
 B=1+G+s\lambda/2,\qquad
 C_T=u+\tfrac\lambda2\log N+\lambda\sup_v(-\log|x|_v)_+ .
$$
The supremum is finite. At every place in $S_m$, the first block price minus the second block price is at most $C_T-\lambda k\log 2$. With $A_m(T)=\sum_{v\in S_m}n_v(\mathbb E P_v(T)-H(T))$, (1) yields the finite relation
$$
 \boxed{L_m(T)=-(m+1)\delta(T)+A_m(T)+e_m,\qquad
 0\le e_m\le (m+1)B\exp\!\left(\frac{C_T-\lambda(m+1)\log2}{B}\right).}
\tag{2}
$$
Indeed, the second block contributes $\mathbb E P_v(T)+\lambda k\log|C_m|_v$, and we subtract $u$ at each place in $S_m$. All other contributions are zero. The error bound is independent of the laws and applies to suprema over fixed families whenever the same uniform bounds hold.

## 4 · From the finite equality to the tests

By (1) of [record](record.md) on integral inputs the finite terms of $A$ are nonpositive. Hence $A_m$ decreases to $A$, possibly $-\infty$. The nonnegative errors in (2) tend to zero. This proves [record (2)](record.md), including the infimum and the finite detection of failure. If $A(T)\ge0$ then $0\le A_m\le A_0$ and division by $m+1$ proves (4) there. If $A(T)<0$ then some normalized term is strictly too small. When $A$ is finite, subtraction of the estimates at $m$ and $2m+1$ with coefficients $2,-1$ eliminates the entire linear term. This gives (5) with no assumption that the contributions at large primes eventually vanish.

Clearing a nonzero common denominator preserves the margin by the product formula, and preserves $H$. Thus it suffices to test integral inputs. The signs in (1) and (2) are important. The individual corrected quantities in (2) are upper bounds for $A(T)$, and no monotonicity of $e_m$ is asserted.
