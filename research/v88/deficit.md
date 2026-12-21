# V88 · Cancellation with a nearly full state space

DEFICIT-088. Hand argument for [the linear join](states.md) with **any** target set $\mathcal F\subseteq\mathcal E$, including arbitrary missing columns. We use a dimension inequality for spans of product tensors. It is related to the product-code dimension inequality in [Diego Mirandola and Gilles Zémor, *Critical pairs for the Product Singleton Bound*, Theorem 3.3](https://arxiv.org/abs/1501.06419v2). Their bound uses the dimension of the stabilizer of the coordinatewise product space. Here we count individual directions for a subsequent matching argument. The proof below is self-contained.

Write $B=NM=|\mathcal E|$, $\delta=|\mathcal F|/B$, $\tau=L/B$, and $\rho_n=B(M,M)/M^2$ using [the rectangle notation](puncture.md). Then
$$
\boxed{\delta\tau\le \rho_n+2(1-\tau).}
\tag{1}
$$
In particular $\tau\le(2+\rho_n)/(2+\delta)$. With no state loss at all the retained target fraction is at most the classical rectangle bound. At the opposite extreme a subexponential loss of states as a **factor** can make $\tau$ small, where (1) gives no information. For few missing columns [puncture](puncture.md) gives a different bound.

## 1 · An elementary rank argument

Work in finite-dimensional vector spaces over any field. Consider $B$ tensors $v_b\otimes w_b$ and set $L=\dim\langle w_b\rangle$. Suppose we can express a family of nonzero tensors $e_d\otimes t_d$ using this list, with $e_d$ independent. Call $d$ exceptional if
$$
t_d\notin\operatorname{span}\{w_b:0\ne v_b\in K e_d\}.
$$
Then the number of exceptional indices is at most $2(B-L)$.

Start with the individual nonzero listed tensors in separate blocks, ignoring zero tensors for the moment. For a block of $m$ entries let $P,H$ be the spans of their first and second factors. Maintain
$$
\dim P+\dim H\le m+1.
\tag{2}
$$
This holds for singletons. Take each required $e_d\otimes t_d$ in turn. Use any expression for it, group the terms by current blocks, and merge all blocks with nonzero subtotals. Previous targets lying in a single block span remain in a single block span.

Here is why (2) persists. Let $A_1,\ldots,A_j$ be the nonzero subtotals in $P_i\otimes H_i$, of ranks $r_i\ge1$. In the tensor product of the two external direct sums their block diagonal has rank $\sum r_i$. The two addition maps onto the actual sums $P,H$ have kernel dimensions $\sum\dim P_i-\dim P$ and $\sum\dim H_i-\dim H$. The rank can drop by at most their sum, by the rank-nullity theorem on each side. The final rank is one. The total dimension loss is therefore at least $\sum r_i-1\ge j-1$. Adding the old inequalities proves (2) on the merged block.

Every target now lies in the span of one block. Its $e_d$ lies in that block's $P$ by contraction on the second factor. A block with $\dim P=1$ cannot host an exceptional target. Every other block can host at most
$$
\dim P\le 2(\dim P-1)\le 2(m-\dim H)
$$
exceptional targets. Sum these bounds. Each discarded zero tensor can have contributed at most one to $L$, and the dimension of a sum of the $H$ is at most the sum of their dimensions. This proves the claim. The factor two in this isolated lemma is sharp. Use the same nonzero $w$ twice with $v_1=e_1+e_2$, $v_2=e_1-e_2$ over the rationals. Both targets are exceptional.

## 2 · Recovering a classical partial table

Fix $a=(x,y)\in\mathcal E$ with $w_a\ne0$. In the lemma put
$$
v_b=p_{x,b}\otimes q_{a,v}\quad (b=(u,v)),\qquad
e_d=e_r\otimes e_s,\qquad t_d=C_d w_a
$$
for $d=(r,s)\in\mathcal F$. The hypothesis is precisely the single-step identity. At most $2(B-L)$ targets are exceptional for this $a$. A nonzero $v_b$ on the line of $e_r\otimes e_s$ requires $p_{x,b}$ on the line of $e_r$ and $q_{a,v}$ on the line of $e_s$, both nonzero. Read off those coordinate labels as **local** outputs, extending the two functions arbitrarily elsewhere.

For each fixed $d$ take all state inputs $a$ for which $d$ is nonexceptional. Count a zero input as nonexceptional. If there are $m_d$ exceptions, the nonexceptional inputs span at least $L-m_d$ dimensions. Choose a basis subset. Their $C_dw_a$ are independent and each belongs to the span of $w_b$ at local output $d$ for its own $a$. We can match these $a$ to distinct such $b$. For example, write the indicated linear combinations and select a nonzero maximal minor of the resulting coefficient matrix. A nonzero term of the determinant gives the matching.

Keep these successes for each $d$. Different $d$ cannot reuse the same pair $(a,b)$ because the two deterministic outputs are fixed. Within each $d$ the matching gives both injectivity requirements of [V87, seam §2](../v87/seam.md). That proof bounds the number of successes by $\rho_n B^2$. The lower bound on our number is
$$
\sum_{d\in\mathcal F}(L-m_d)\ \ge\ |\mathcal F|L-2B(B-L).
$$
Divide by $B^2$ to obtain (1). At $L=B$ this can be read directly in the basis $w_b$. The rank argument supplies the error term for a deficient list of states.

The bound does not apply to a degeneration in which the identity holds only after taking a limit, or to a chain whose local errors cancel at a later step.

## 3 · Why the two-element field changes the constant

Over any field with at least three elements the two in §1 is best possible. Take the same nonzero $w$ twice with first factors $e_1+e_2$ and $e_1+c e_2$, where $c\notin\{0,1\}$. This includes larger fields of characteristic two.

Over $\mathbb F_2$ replace the coefficient of state loss in (1) and in the exceptional-index estimate by $3/2$. For a block in (2) with $p=\dim P\ge3$, use $p\le 3(p-1)/2$ immediately. Consider a block with $p=2$. One exceptional direction is already covered by $m-\dim H\ge1$. Suppose it hosts two exceptional targets. The possible nonzero first factors are $e_1,e_2,e_1+e_2$ in their basis. Write $H_1,H_2,H_3$ for the spans of second factors in those three groups.

In an expression for $e_1\otimes t_1$ the coefficient of $e_2$ vanishes. Thus $t_1\in H_1+(H_2\cap H_3)$ and $t_1\notin H_1$. Similarly $t_2\in H_2+(H_1\cap H_3)$ and $t_2\notin H_2$. Choose nonzero $a\in H_2\cap H_3$ and $b\in H_1\cap H_3$. The vectors $(0,a,a)$ and $(b,0,b)$ in the external direct sum are independent and killed by addition. Hence
$$
m-\dim H\ge\dim H_1+\dim H_2+\dim H_3-\dim H\ge2 .
$$
This suffices. For sharpness use identical nonzero $w$ on the three independent binary first factors $110,101,111$. None is a coordinate vector and all three coordinate directions are recoverable. There are three exceptions with deficiency two. Sharpness here and above concerns the elementary lemma. We do not claim sharpness after passing to a join.
