# V88 · Exact recovery only at the end of a chain

CHAIN-088 and ROBUST-088. Hand proof for review. The previous [state condition](states.md) required a successful update at every step. Here we permit arbitrary linear operations on all legs at the same site, including the two reports belonging to different steps. We require an invertible final answer for each complete target word. There is **no** condition on what survives at the internal cuts.

**Result.** In the full format of [the V87 chain](../v87/latin.md), the six pairs cannot be joined this way for any positive chain length or number of parallel copies. This holds over every field and for algebraic degenerations on that format. For a real or complex approximation, measured by a specified relative operator error, the lower bound is
$$
\sqrt{(1-\rho_n)/2},
$$
where $\rho_n$ is the [V87 rectangle fraction](../v87/seam.md). It starts at $1/\sqrt8$ and tends to $1/\sqrt2$. A proof of price equality could use other formats, extra resources with vanishing cost per copy, fewer outputs, or a smaller-dimensional final record. The result gives no strict price inequality.

## 1 · What is allowed?

Take a finite bipartite graph $\mathcal E$ with $N$ rows, $N$ columns and common positive degree $M$ on both sides. Let $B=NM$, $K$ be a field and $t\ge1$. There are $t+1$ independent complete labels $a_i=(x_i,y_i)\in\mathcal E$, $0\le i\le t$. At each $1\le i\le t$ a center sees $(a_{i-1},a_i)$. Between two neighboring output pairs a single observer can see
$$
x_{i-1},\quad a_i,\quad y_{i+1}
$$
and can output **jointly** the row of target $d_i$ and the column of target $d_{i+1}$. The first observer sees $(a_0,y_1)$ and outputs just the first column. The last sees $(x_{t-1},a_t)$ and outputs just the last row. The two endpoints see $a_0$ and $a_t$ respectively. All outputs are unrestricted linear maps on the available basis states, so they can be zero or superpositions. Sum over the input labels, as in a tensor restriction.

For the placements of the six pairs write $d=X-Y$, with $X,Y$ independent. Place the $i$-th copy at displacement $id$ with an extra copy of its data at $(i+1)d$. Centers are at $id$. An exterior site at $Y+(i+1)d$ sees the first component of $a_{i-1}$, both components of $a_i$ and the second component of $a_{i+1}$ when these exist. The two outermost sites with no required output can supply arbitrary scalar weights, absorbed at the endpoints. Thus the model includes arbitrary joint maps at coincident sites in that arrangement. Independence of $X,Y$ keeps centers distinct from exterior sites.

For $d_i=(r_i,s_i)$ in $\mathcal E$ let $e_{d_i}$ be its full basis label at the center. The target tensor is
$$
\sum_{\mathbf d\in\mathcal E^t}
  \left(\bigotimes_{i=1}^t e_{d_i}\otimes e_{r_i}\otimes e_{s_i}\right)
   \otimes C_{\mathbf d},
\tag{1}
$$
with $B$ by $B$ invertible endpoint matrices. They can depend on the *whole word*. In particular no local factorization of $C_{\mathbf d}$ is assumed. The reversible endpoint rule of V87 is a special case. Regrouping indices does not change the stated local maps.

## 2 · Just one interface suffices

Fix one suffix $d_2,\ldots,d_t$ and evaluate the associated center and report coordinates. Order the remaining indices as a map
$$
F: U^*\otimes(K^{\mathcal E})^*
 \longrightarrow (K^N\otimes Z)\otimes K^N ,
$$
where $U,Z$ are the two endpoint spaces of dimension $B$, and the right side is row, other endpoint, column. The target $G$ is
$$
G(\alpha\otimes e_{rs}^*)=e_r\otimes C_{rs}\alpha\otimes e_s
\qquad((r,s)\in\mathcal E).
\tag{2}
$$
It is injective. For a chain of local maps the result has the form
$$
F(\alpha\otimes\ell)=
 \sum_{a=(x,y),\ b=(u,v)\in\mathcal E}
 \alpha(A_a)\,\ell(c_{ab})\, w_{x,b}\otimes q_{a,v}.
\tag{3}
$$
Here $A_a\in U$, $c_{ab}\in K^{\mathcal E}$, $w_{x,b}\in K^N\otimes Z$, $q_{a,v}\in K^N$. To check the crucial independence from $y$, fix $a=a_0,b=a_1$. The first observer contributes $q_{a,v}$ and the center contributes $c_{ab}$. Every later operation sees at most $x$ from $a$. Contract the suffix, leaving the first row and final endpoint as the **one arbitrary vector** $w_{x,b}$. In the one-step case we even allow this vector to be entangled. No subsequent step assumes a path with nonzero weight can be singled out.

## 3 · Two nested subspaces

Assume (3) is injective. The $A_a$ must be a basis, since otherwise a nonzero $\alpha$ killing all of them would be in the first factor of the kernel. Let $\alpha_a$ be the dual basis and fix any $x$. Define
$$
H_x=\langle\alpha_{(x,y)}:(x,y)\in\mathcal E\rangle,\quad
D_v=\langle w_{x,(u,v)}:(u,v)\in\mathcal E\rangle,\quad
Q_v=\langle q_{(x,y),v}:(x,y)\in\mathcal E\rangle .
$$
Each has dimension at most $M$, with equality for $H_x$. By (3)
$$
F(H_x\otimes(K^{\mathcal E})^*)\subseteq\sum_v D_v\otimes Q_v .
$$
The left dimension is $MB=NM^2$, precisely the sum of the $N$ individual upper bounds on the right. Thus equality holds, all $D_v,Q_v$ have dimension $M$, and the sum is direct. Next fix a single $a=(x,y)$. The same count, now $B=NM$, gives
$$
F(K\alpha_a\otimes(K^{\mathcal E})^*)=\bigoplus_v D_v\otimes K q_{a,v}.
\tag{4}
$$
All the $q_{a,v}$ here are nonzero.

Fix a single $v$ and write $D=D_v$, $Q=Q_v$, $q=q_{a,v}$. The two observations we need are
$$
D\otimes Q\subseteq\operatorname{im} F,\qquad
D\otimes Kq\subseteq F(K\alpha_a\otimes(K^{\mathcal E})^*).
\tag{5}
$$
The same $D$ appears in both. This common subspace is the reason the argument survives cancellations elsewhere in the chain.

## 4 · Exact and algebraic conclusions

Suppose $F=G$. For the first inclusion in (5), take any row where some vector of $D$ has a nonzero component and any column where some vector of $Q$ is nonzero. Their pair must belong to $\mathcal E$, by (2). The active rows and columns therefore form a complete rectangle. There are at least $M$ active columns because $\dim Q=M$.

For the second inclusion choose any $s$ with $q_s\ne0$. At each active row $r$, the projection of $D$ onto $Z$ at $r$ must lie in the **one line** $K C_{rs}\alpha_a$. Consequently there are at least $M$ active rows. The graph must contain a complete $M$ by $M$ rectangle.

This necessity persists in the Zariski closure. Work over an algebraic closure and in the open set of injective $F$. The existence of an $M$-space $D$, an $M$-space $Q$, a line $Kq\subseteq Q$ and a line $K\alpha\subseteq U^*$ satisfying (5) is a closed condition there. Indeed the images of $F$ and of its restriction to $K\alpha\otimes(K^{\mathcal E})^*$ have constant dimensions. All inclusions are vanishing of the appropriate enlarged minors on coordinate charts. The parameter spaces of the subspaces and lines are projective Grassmannians, so projection onto the $F$ coordinate is closed. This uses the standard fact that projective morphisms are proper, hence universally closed. Intersecting a closure with the open injective locus is the relative closure of the injective members. Evaluation of the specified suffix is linear, so any degeneration of the full target would also give one here. We have made no boundedness assumption on the individual coefficients.

For a group relation the complete rectangle exists precisely for cosets of subgroups by [V87, seam §3](../v87/seam.md). A common reversible operation then gives the full construction for a suitable family of permutation matrices in (1). For the six pairs on words of length $n\ge1$ there is no such rectangle. The neighbors of a column determine that column. The result excludes even a single full-size slice of the indicated form with all first labels present and invertible $C_{rs}$.

## 5 · A quantitative real and complex test

Use the usual Euclidean norms in the displayed tensor bases. On the slice let
$$
\epsilon=\sup_{\xi\ne0}\frac{\|(F-G)\xi\|_2}{\|G\xi\|_2},
\qquad \rho=\max_{|S|=|T|=M}\frac{|\mathcal E\cap(S\times T)|}{M^2}.
$$
Then
$$
\boxed{\epsilon^2\ \ge\ (1-\rho)/2.}
\tag{6}
$$
In particular $\|F-G\|_{\rm op}\ge \sigma_{\min}(G)\sqrt{(1-\rho)/2}$ where $\sigma_{\min}(G)=\min_{rs}\sigma_{\min}(C_{rs})$. For unitary updates this is an ordinary absolute operator error. The same lower bound applies to the full map from the first endpoint and all centers to the other endpoint and all reports, by restriction and projection to this slice.

We need only treat $\epsilon<1$, when $F$ is injective. For any input subspace $H$ and unit vector $z\in F(H)$ the squared norm of the orthogonal projection of $z$ to $G(H)$ is at least $1-\epsilon^2$. Indeed take $\xi\in H$ with $F\xi=z$. The distance from $G\xi$ to $Kz$ is at most $\epsilon\|G\xi\|$. The angle between the two lines is the same in either direction.

Choose orthonormal bases $p_i$ of $D$ and $q_j$ of $Q$ from (5). Write $p_i(r)\in Z$ for the component at row $r$. Set
$$
a_r=\sum_i\|p_i(r)\|^2,\qquad b_s=\sum_j|q_j(s)|^2 .
$$
Both totals are $M$ and $0\le b_s\le1$. Projecting all $M^2$ products via the first inclusion in (5), using the support in (2), gives
$$
M^2(1-\epsilon^2)\le\sum_{(r,s)\in\mathcal E}a_r b_s .
\tag{7}
$$

Normalize the particular $q$ of (5) to length one. Apply the second inclusion and sum over just the $M$ vectors $p_i\otimes q$. The projection onto $G(K\alpha_a\otimes(K^{\mathcal E})^*)$ uses the line of $C_{rs}\alpha_a$ at each allowed pair. For a fixed $r,s$ the sum of the squared projections of $p_i(r)$ on that unit line is at most $a_r$, and at most one by Bessel's inequality applied to the orthonormal $p_i$ and a unit vector concentrated at row $r$. Therefore
$$
M(1-\epsilon^2)\le \sum_{(r,s)\in\mathcal E}|q(s)|^2\min(a_r,1)
\le \sum_r\min(a_r,1).
\tag{8}
$$
The excess above one in the $a_r$ has total at most $M\epsilon^2$. Removing it in (7) costs at most $M^2\epsilon^2$. The remaining weights are in $[0,1]$ with totals at most $M$. A nonnegative bilinear sum under these constraints is bounded by the maximum over two $M$-element sets, by filling the largest coefficients first on each side in turn. This proves (6).

For the six pairs, [the V87 proof and checks](../v87/seam.md) give the first four rectangle numerators $3,10,35,116$ over $4^n$. The corresponding lower bounds on relative error, rounded **down**, are $0.3535,0.4330,0.4759,0.5229$. The simple analytic bound $\rho_n\le (2/3)^{n/3}$ already proves convergence of the lower bound to $1/\sqrt2$. We do not assert that the error bound is attained.

## 6 · Boundary of the result

Equation (5) uses the **exact count of available input paths at the first interface**. For a smaller terminal dimension or missing first targets the equalities of dimensions need not hold. A sum of several chains introduces an extra term index and also invalidates the count. The [long-chain information bound](paths.md) treats some losses in format at the cost of a new assumption on how the observers act. The two arguments answer different questions.
