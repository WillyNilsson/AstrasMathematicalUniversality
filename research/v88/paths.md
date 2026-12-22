# V88 · Surviving a long chain with fewer states

PATHS-088, LIST-RATE-088. Hand argument and [exact checks](../../diagnostics/paths88.py). These are bounds on a model for the [original price problem](../findings-088.md). They impose no assumption of successful local state updates. We allow a different transition at every step and arbitrary cancellations in the final matrix product.

**What changes from [the full obstruction](chain.md)?** The endpoint dimension can be smaller, targets can be dropped, and the final recovery can concern selected words only. Here each observer uses the indicated neighboring labels for its own report, separately at each step. A joint operation on the outputs of *different* steps at the same site is outside this argument. The full-format proof allows those joint operations. The two results are complementary.

## 1 · A path condition

Use $n$ copies of the six pairs. The state alphabet $\mathcal E$ consists of pairs of ternary words differing in every coordinate. Write
$$
N=3^n,\quad M=2^n,\quad B=6^n,\quad
a=\log 3,\quad k=\log2,\quad b=\log6.
$$
For $t\ge1$ steps use input states $A_0,\ldots,A_t$ in $\mathcal E$. At step $i$ write $A_{i-1}=(X,Y)$ and $A_i=(U,V)$. Allow a **list** of rows depending only on $(X,A_i)$ of size at most $p_i\ge1$, and a list of columns depending only on $(A_{i-1},V)$ of size at most $q_i\ge1$. The actual output $D_i=(R,S)$ must use symbols on those lists and must lie in $\mathcal E$.

Take any nonempty collection $\mathcal T\subseteq\mathcal E^t$ of required words. For each such word require $L\ge1$ paths with these labels, **pairwise distinct at every individual layer**. The chosen paths can depend on the complete word. No disjointness between words is required. Put
$$
g=b-\frac{\log L}{n},\qquad
\Delta=b-\frac{\log|\mathcal T|}{nt},\qquad
s=\frac{1}{nt}\sum_i\log(p_i q_i).
\tag{1}
$$

This necessary condition follows from final rank at least $L$ in a chain of matrices over any field. For a prescribed word evaluate the observer and center coordinates. A step matrix at $(A_{i-1},A_i)$ has entry the product of the selected center coefficient and the two selected observer coefficients. Take their supports as the lists (padding empty lists if needed). The product of the matrices, even after arbitrary linear endpoint transformations, has rank at most that of the untransformed product. A nonzero $L$ by $L$ minor of the product has a nonzero summand in Cauchy–Binet. In each of the selected minors choose a nonzero determinant term. This gives the required paths. Equivalently, fewer than $L$ vertices separating the two ends would bound the rank by less than $L$. This step uses only the rank on the matching output coordinates. It does not impose any vanishing on incorrect outputs.

## 2 · Two entropy budgets

Draw the target word uniformly and then one of its $L$ paths uniformly. The state $A_i$ together with the target word identifies the path, so at every layer
$$
H(A_i\mid D_1,\ldots,D_t)=\log L .
$$
No uniformity or independence of the input states is assumed.

At each step define
$$
h_i=H(R,S\mid X,V),\qquad j_i=I(R;S\mid X,V),\qquad
\ell_i=H(R\mid X,A_i)+H(S\mid A_{i-1},V)\le\log(p_iq_i).
$$
The first constraint is
$$
\boxed{\sum_i j_i\le n g+nt(\Delta+s).}
\tag{2}
$$
Indeed, conditioned on $X,V$, attach $U$ to $R$ and $Y$ to $S$. Mutual information cannot decrease. Expansion by the chain rule gives
$$
j_i\le I(U;Y\mid X,V)+\ell_i-H(D_i\mid A_{i-1},A_i)
\le I(A_{i-1};A_i)+\ell_i-H(D_i\mid A_{i-1},A_i).
$$
The sum of successive mutual informations is at most $(t+1)nb-H(A_0,\ldots,A_t)$ by conditioning on the whole past. The sum of the subtracted entropies is at least $H(D_1,\ldots,D_t\mid A_0,\ldots,A_t)$. The joint entropy of word and path is $\log|\mathcal T|+\log L$. This proves (2). The subtracted entropies matter when the observers have more than one possible output.

The second constraint is
$$
\boxed{(1-1/t)(2b-g)\le 2a+\frac{1}{nt}\sum_i(h_i-j_i)+s+2\Delta .}
\tag{3}
$$
To see this, giving the previous state and then $V$ costs at most $\log N$ for the extra symbol. Use the column list, then condition the row on the column. This gives
$$
H(D_i\mid A_{i-1})\le\log N+H(S\mid A_{i-1},V)+H(R\mid S,X,V).
$$
Reverse the roles for $H(D_i\mid A_i)$. Together these are at most $2\log N+h_i-j_i+\ell_i$.

On the other hand for $1\le i<t$,
$$
\log L+H(D_i,D_{i+1})\le H(A_i,D_i,D_{i+1})
\le nb+H(D_i\mid A_i)+H(D_{i+1}\mid A_i).
$$
The sum of neighboring-pair entropies is at least twice the whole-word entropy minus $2nb$. Indeed the odd and even starting indices each give disjoint pairs, with just two uncovered endpoints in total. Add the inequalities, including the two unused nonnegative conditional entropies at the ends. Substitution of (1) gives (3).

## 3 · Why small lists force the old ceiling

Write $\mathcal C$ for the compact convex hull of $(I(P;Q),H(P,Q))$ over all laws on the single-letter six pairs. At each step and coordinate condition on $X,V$ and **both** earlier output prefixes in that step. Average these conditional one-letter laws over the $nt$ positions and conditioning events. Their entropy average is $\sum_i h_i/(nt)$ by the chain rule. Their mutual information average is **at most** $\sum_i j_i/(nt)$, since each marginal chain rule conditions on only its own earlier symbols. Hence there exists $(j,h)\in\mathcal C$ with
$$
j\le g/t+\Delta+s,\qquad
(1-1/t)(2b-g)\le 2a+h-j+s+2\Delta.
\tag{4}
$$
At $j=0$ every contributing law is independent. A rectangle of off-diagonal ternary pairs has at most two edges, so $h\le k$. This is attained by fixing a row and varying the column.

As $t\to\infty$ with $\Delta+s\to0$, compactness and (4) give
$$
\limsup\frac{\log L}{n}\le \log3 ,
$$
even when $n$ grows with $t$. At fixed $n$ with all outputs and ordinary single-symbol observers this means $L\le3^n$ for all sufficiently long chains. The [full-target construction](states.md) attains $3^n$ for every length. With the same calculation for a regular graph with $r$ rows of degree $m$, the limiting ceiling is $\log(r C/m)$ per coordinate, where $C$ is the largest number of edges in a complete rectangle. This ceiling is below $\log(rm)$ unless there is a complete $m$ by $m$ rectangle.

## 4 · How large would the lists have to be?

Let $K(\theta,\theta)=\max\sum_{i\ne j}u_i^\theta v_j^\theta$ over two three-element probability vectors. As in [V87, seam §4](../v87/seam.md), Gibbs' inequality gives
$$
(1-\theta)h-\theta j\le\log K(\theta,\theta)
$$
on the entire convex hull. Indeed the left side for one law is the joint entropy minus $\theta$ times the two marginal entropies. Taking $u,v$ to be the two marginals gives the inequality. For $1/2\le\theta<1$ insert it in (4), using $2\theta-1\ge0$ on $j$. This gives the finite bound
$$
2(1-\theta)k-\log K(\theta,\theta)
\le \theta s+\Delta+
\left(1-\theta+\frac{3\theta-2}{t}\right)g
+\frac{2(1-\theta)b}{t}.
\tag{5}
$$
In particular $\theta=2/3$ and [the analytic V87 calculation](../v87/seam.md) give
$$
\log(3/2)\le 2s+3\Delta+g+2b/t.
$$

For a stronger test use $\theta=9/13$. The [integer certificate](../../diagnostics/paths88.py) proves
$$
K(9/13,9/13)<4^{4/13}\,(0.86319243),\quad
0.86319243<(1.23677)^{-9/13}.
$$
Thus any such chain satisfies
$$
\boxed{9\log(1.23677)<9s+13\Delta+(4+1/t)g+8b/t.}
\tag{6}
$$
At full rate on both the state and target alphabets ($g+\Delta\to0$, $t\to\infty$), the geometric mean of the products $p_i q_i$ must be at least $(1.23677-o(1))^n$. This is a joint condition. It does not impose this size on each observer separately.

**Certificate.** Hölder's inequality reduces the first bound on $K$ to checking
$$
\sum_{i<j}(u_i^{9/13}+u_j^{9/13})^{13/4}<4(0.86319243)^{13/4}
$$
on the sorted probability triangle. Use the same triangle subdivision and tangent argument as in V87, now with different exponents. The upper tangent to $u^{9/13}$ at $z>0$ is $z^{9/13}(4+9u/z)/13$. The left side after replacing the inner powers by these positive affine upper bounds is convex and so takes its maximum on a vertex. The script rounds the upper terms up and the right-hand power strictly down with denominator $10^{11}$. It visits 3,881 triangles through depth 11. Integer powering is the only decision rule for the root bounds.

**A limit of these two entropy tests.** Setting $g=\Delta=1/t=0$ in (4), a law with $h\ge 2k$ and $j=s$ passes. Use counts
$$
\begin{pmatrix}
0 & 2227 & 4039\\
424 & 0 & 2227\\
147 & 424 & 0
\end{pmatrix}.
$$
Their sum is 9488. Direct integer powering in the same script gives $h>\log4$ and $\exp(j)<1.236771$. Thus the minimum allowed $\exp(s)$ in the limiting relaxation (4) lies between $1.236770$ and $1.236771$. A passing law is **not a construction**. Improving this threshold substantially would need information discarded by (4), such as the actual coefficient cancellations, the consistency of paths across many sites or additional rank constraints.
