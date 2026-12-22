# V88 · Proof of the order criterion

[Statement and arrays](ordercut.md) · [Consequences](orderhull.md) · [Checks](orderchecks.md)

## 1 · Subtract the same number on both sides

Use (56)–(58). In a calculation at one finite place $v\mid p$ write $b=b_n,h=h_n$ and $c=-\lambda\log|s_n|_v$. Write $d=\lambda n\log n$. For $p\in J$ we have $d\le c<d+\lambda\log p$. Elsewhere $c=0$. Define
$$
  S_c(x)=b\log(2e^{h/b}+e^{(x-c)/b}),\qquad
  C_n=\sum_{v\ {\rm finite}} n_v\,[S_0(u)-S_c(u)] .
$$
Only places over $J$ contribute. Both arrays in (58) have geometric value $S_0(u)+g\log2$ by full rank on the frame. The infinite terms agree independently of the optimizer by [the common scalar Gram proof](tight.md). At each place the ordinary sum bound gives $P(Y_n(U))\le S_c(u)$ and every normalized price attains this bound. The same holds for the two-site maximum on $D_g$. Exact additivity for each price and one normalized tuple therefore give
$$
 \Phi(Y)=C_n+d_{\lambda\log\ell}(g).
$$
For the first array define
$$
 R_n(g)=K_n[\Phi(X)-C_n].
$$
The bit is yes exactly when $R_n(g)\le K_n d_{\lambda\log\ell}(g)$. We will show
$$
    0\le R_n(g)\le L_{\mathcal C}(\Pi),\qquad
    R_n(g)\longrightarrow L_{\mathcal C}(\Pi)
       \quad\text{uniformly in }g>0 .
\tag{60}
$$
This order statement uses exact comparison. Uniformity here does not provide a rate in $n$.

## 2 · The local estimates, including the places without an extra coefficient

Set
$$
 x=u-P(X_n),\quad y=h-P(W_{n,1}),\quad z=h-P(W_{n,2}),\quad
 A=e^{(u-c)/b},\quad M=e^{h/b}.
$$
These deficits are nonnegative by the common frames and integrality. Also $y,z\le h$ by projection, $A\le M$ since $u\le h$, and $M=2^{1/\sqrt2}<2$. At each $v$ the input deficit $x$ is bounded independently of $n,P$ by $u-\lambda\log|\xi|_v$ using a fixed nonzero entry $\xi$ in the product of the $T_i$. Denote this bound by $L_v$.

The residual $R_n(g)$ is the minimum over $\mathcal C$ of the total weighted expected values of
$$
    K_n\,[S_c(u)-P(Y_n(X_n))+g\log2-P(I_g)] .
$$
It is legitimate to subtract $C_n$ before summing since $C_n$ has finite support. The last two terms in brackets have nonnegative sum, zero for normalized prices. The first difference is nonnegative by
$$
     P(Y_n(X_n))\le b\log(Ae^{-x/b}+Me^{-y/b}+Me^{-z/b}) .
$$
Use $\log t\le t-1$ on the ratio of this argument to $A+2M$. For $0\le q\le L$, $b(1-e^{-q/b})\ge q e^{-L/b}$ by $e^{q/b}\ge1+q/b$. We obtain
$$
 K_n[S_c(u)-P(Y_n(X_n))]
 \ \ge\ \frac{K_n A}{A+2M} e^{-L_v/b} x
       +\frac{K_n}{6}(y+z).
\tag{61}
$$
Indeed $M/(A+2M)\ge1/3$ and $e^{-h/b}\ge1/2$. This coefficient of $y+z$ applies at **every** finite place even if $c=0$.

For $p\in J$ the multiplier $K_nA/(A+2M)$ is between $e^{-\lambda\log p/b}$ and 1, by the rounding interval for $c$. For normalized prices the sum law is exact and $y=z=0$. Thus at the selected primes
$$
 K_n[S_c(u)-P(Y_n(X_n))]=K_n[S_c(u)-S_c(u-x)]\le x.
\tag{62}
$$
Use the derivative at $u$ as an upper bound on the derivative over $[u-x,u]$. At every unselected place a normalized price gives zero residual by the integral equivalence $X_n\sim U$.

## 3 · Passing to the normalized choice

The importance of the ideal columns is that at $v\ne v_i$ they have a unit entry, so the stack for $i$ and $U_i$ are equivalent by integral row maps over the valuation ring. This includes other places over the same rational prime. At $v_i$ the column is equivalent to one local scalar of order $n$. The stack projects to $T_i$ and its price tends to $P(T_i)$ by the soft sum bound. More explicitly, choose a positive upper bound $b_i$ on the fixed support width. With $\alpha_i=\lambda\log p_i/e_{v_i}$ for $v_i\mid p_i$ and any nonzero entry $\xi_i$ of $T_i$, the excess is at most
$$
 b_i\exp\!\left((u_i-\lambda\log|\xi_i|_{v_i}-n\alpha_i)/b_i\right).
$$
This is the [stack estimate](stableproof.md) with a projection lower bound in place of primitivity. At every place $P(X_n)$ decreases weakly with $n$ since $\mathfrak p^{n+1}\subseteq\mathfrak p^n$. Only one integral map from the earlier stack to the later one is needed here.

Let $F$ consist of all places over $J$ and exhaust the finite places by finite sets $F_j$ containing $F$. Put
$$
 f_j(\mu)=\sum_{v\in F} n_v\int (u-P(X_j))\,d\mu_v,\qquad
 d_j(\mu)=\sum_{v\in F_j} n_v\int
    (2h_j-P(W_{j,1})-P(W_{j,2}))\,d\mu_v .
$$
Both are continuous and increase weakly with $j$. For the wire deficits use the straight connectors as in [the binary proof](binaryproof.md). The common zero set of all $d_j$ is $\mathcal C^0$ by [two-axis rigidity](anchors.md). On that set $\lim_j f_j$ equals the objective in (56) for the given tuple. In the limit each factor at an unintended place has exactly its $u_i$ value, so it contributes zero. Repeated entries of the list contribute repeatedly by additivity.

Equation (62) gives $R_n(g)\le f_n(\mu)$ for every normalized tuple. For the other direction hold $j$ and $0<s<1$ fixed. Since $F$ is finite, for large $n$ the coefficient of $x$ in (61) is at least $s$ at all $v\in F$, and $K_n/6\ge j$. Use $n\ge j$, sum and minimize to obtain
$$
 R_n(g)\ge s\min_{\mu\in\mathcal C}(f_j(\mu)+j d_j(\mu))
 \qquad\text{for all }g.
$$
A bound $B$ for every minimum on the right before multiplication by $s$ gives nested nonempty closed sets $f_j+j d_j\le B$. A common point by compactness has every $d_j=0$ by monotonicity and growth of the multiplier, and every $f_j\le B$. Conversely a normalized tuple with limit at most $B$ gives these bounds. This proves (60) by letting $j$ grow and $s$ tend to one. No uniform summability of tails is required. The cost at the unselected places is why a non-normalized optimizer cannot escape detection outside $F$.

## 4 · Recovering the number

For $0\le a<b'$ take $a<t\log2<b'$ with $t>0$. At $g=t/K_n$ the number $K_n d_{\lambda\log\ell}(g)$ tends to $t\log2$. By continuity there are positive **rational** spacings with that number in the interval $(a,b')$ at every sufficiently large stage. If $B<L_{\mathcal C}(\Pi)$ choose $B<b'<L_{\mathcal C}(\Pi)$. By (60) all sufficiently late stages have $R_n(g)>b'$ for all $g$. Choosing the threshold between $B$ and $b'$ gives a no answer. If $B\ge L_{\mathcal C}(\Pi)$, (60) gives a yes for every threshold above $B$. This is (59).

In particular the supremum of zero and the thresholds with no answers is exactly (56). The relevant numbers can be much smaller than the absolute size of either margin. No numerical precision guarantee for an implementation evaluating nearly tied margins is implicit in a theorem that assumes exact order.
