# V88 · The cost of losing columns in a linear join

PUNCTURE-088. Hand argument for review. We use exactly [the single-step identity](states.md) with one change. The target $\mathcal F$ can miss whole columns. A separate [rank bound](deficit.md) makes no assumption on their number. See the [attaining cases](boundary.md) and [checks](checks.md).

## 1 · Result

Let $\mathcal E$ be the $n$-fold power of a regular group relation as in [states §1](states.md). There are $N$ rows and columns, each of degree $M$. The permitted target $\mathcal F\subseteq\mathcal E$ has density $\delta=|\mathcal F|/(NM)$. Let $k$ count the columns of $\mathcal E$ missed altogether by $\mathcal F$. Define a rectangle count for $1\le l\le M$ by
$$
B(M,l)=\max_{|S|=M,\,|T|=l}|\mathcal E\cap(S\times T)|.
$$
Write $b_x$ for the dimension of the span of the states $w_{(x,y)}$ in row $x$. If any $b_x\ge l$, then
$$
\boxed{\displaystyle
\delta\le \frac{B(M,l)}{Ml}+\frac{lkM}{N}.}
\tag{1}
$$
In particular this is necessary if the total state dimension $L>N(l-1)$. The estimate is useful for small numbers of lost columns. An arbitrary number of missing edges **in the remaining columns** is permitted.

For the six pairs, $N=3^n$ and $M=2^n$. In the table $n\ge1$ for the first row and $n\ge2$ for the second.

| Condition | Necessary upper bound on $L$ |
|---|---:|
| $\delta>3/4+2k(2/3)^n$ | $3^n$ |
| $\delta>2/3+3k(2/3)^n$ | $2\cdot 3^n$ |

For $k=0$ the first threshold is exact for every $n\ge3$. At $\delta=3/4$ there exist targets attaining $2\cdot 3^n$ states. The second threshold is sharp in the limit. These are statements about the specified class of joins. They give no strict lower bound on the unmodified tensor price.

## 2 · Allow the missing columns, then remove a common subspace

Fix $l$ input edges $a=(x,y)$ with the same $x$ and independent $w_a$. Project the second observer onto the coordinates of the $N-k$ surviving target columns $s$. For each of these $a$, the matrix $Q_a$ of the projected $q_{a,v}$ has full row rank, by the right side of the identity and invertibility of $C_{(r,s)}$. Choose any invertible submatrix on a set $I_a$ of $N-k$ input columns $v$. The choice may depend on $a$.

Form the **same** subspace $U$ on the first observer for all $l$ inputs, spanned by the $p_{x,(u,v)}$ for every $v$ omitted from at least one $I_a$ and every $(u,v)\in\mathcal E$. Then $\dim U\le lkM$. In the quotient by $U$, select a basis from the images $\bar e_r$ of the standard basis vectors. Call its row set $R$, so $|R|=N-\dim U$. Retain targets
$$
\mathcal F'=\{(r,s)\in\mathcal F:r\in R\},\qquad
|\mathcal F'|\ge|\mathcal F|-lkM^2 .
$$
No more inversions are needed if some columns of $\mathcal F'$ now vanish. We chose the matrices first.

Apply the quotient on the first observer of the identity. All terms for $v\notin I_a$ disappear. Apply $(Q_a|_{I_a})^{-1}$ on the second observer. A nonzero determinant term gives a bijection $\pi_a:I_a\to\{s\text{ surviving in }\mathcal F\}$ such that for every $v\in I_a$ and $(r,\pi_a(v))\in\mathcal F'$,
$$
\bar e_r\otimes C_{(r,\pi_a(v))}w_a
\ \in\
D_v:=\operatorname{span}\{\bar p_{x,(u,v)}\otimes w_{(u,v)}:(u,v)\in\mathcal E\}.
\tag{2}
$$
Every $D_v$ has dimension at most $M$, even at columns that occurred in the common deletion. The assertion follows also for empty target sets, for which the desired bound is immediate.

## 3 · Why the linear and classical counts agree as upper bounds

Fix $v$ and let $m_s$ count the chosen $a$ with $v\in I_a$ and $\pi_a(v)=s$. Then $\sum m_s\le l$. Put
$$
j_r=\max\big(\{m_s:(r,s)\in\mathcal F'\}\cup\{0\}\big).
$$
For each $r$ with $j_r>0$, choose a maximizing $s$. The $j_r$ tensors in (2) at that $r,s$ are independent, since we used the **same** invertible $C_{(r,s)}$ on independent $w_a$. Distinct retained rows give a direct sum. Consequently
$$
\sum_r j_r\le\dim D_v\le M .
$$
This joint estimate strengthens the individual multiplicity constraints of [states §3](states.md).

For $i\ge1$ take $S_i=\{r:j_r\ge i\}$ and $T_i=\{s:m_s\ge i\}$. Their respective total sizes are at most $M$ and $l$. With $d'_s$ the column degrees in $\mathcal F'$ we have
$$
\sum_s m_s d'_s
 \le\sum_i|\mathcal E\cap(S_i\times T_i)|\le B(M,l).
$$
The second step is the [two-list argument of V87](../v87/seam.md). It works for different totals since both are at most $M$. For clarity, two pairs of sizes $(a,b),(c,d)$ can be combined by translating the second pair by a common random left multiplication. Counting cross edges and charging for repeated vertices bounds the expected surplus from below by
$$
[M(ad+bc)-(b+d)ac-(a+c)bd]/N .
$$
For $A=a+c,B=b+d>0$ the numerator divided by $AB$ is
$M(a/A-b/B)^2+(M-A)(a/A)(c/A)+(M-B)(b/B)(d/B)\ge0$. The zero-total case is trivial. Combine the pairs, filling unused positions as needed.

Sum over $v$. Each $\pi_a$ uses each original surviving column once. We obtain $l|\mathcal F'|\le N B(M,l)$. This proves (1).

## 4 · Three colors

The neighbor sets of two different ternary columns at Hamming distance $j$ intersect in $M2^{-j}$ rows. Thus $B(M,2)\le M+M/2$, attained using any adjacent columns and the full neighbors of one of them.

For three columns, each of the $M$ rows contributes at most one plus its number of neighboring pairs among the three, with a subtraction of one if all three are neighbors. If the columns all have distance one from each other, they vary on one coordinate and no row meets all three. This gives at most $2M$ incidences. If at most one pair has distance one the sum of pair intersections is at most $M$. In the remaining case two steps of length one use different coordinates. The three pair intersections have sizes $M/2,M/2,M/4$, with triple intersection $M/4$. The same $2M$ bound follows. It is attained by varying one coordinate of the columns freely and fixing the rest. There are $3\cdot 2^{n-1}\ge M$ rows each meeting two of these columns.

For a growing $l$, let $V_n(j)=\sum_{b=0}^j\binom nb2^b$ for $0\le j<n$. Cauchy–Schwarz on the row degrees into a set of $l$ columns yields
$$
\left(\frac{B(M,l)}{Ml}\right)^2
 \le \frac{V_n(j)}{l}+2^{-j-1}.
\tag{3}
$$
Indeed, the sum of squared degrees over **all** rows is the sum of ordered column intersection sizes. For each column at most $V_n(j)$ others, including itself, are near, and all farther terms are at most $M2^{-j-1}$.

Suppose $\delta\ge\exp(-o(n))$ and $k\le(3/2)^n\exp(-\eta n)$ for some fixed $\eta>0$. For any $0<\epsilon<\min(\eta,\log2)$ set $l=\lfloor\exp(\epsilon n)\rfloor$. Choose a small $\beta>0$ with $H(\beta)+\beta\log 2<\epsilon$ and $\beta<1/2$, and use $j=\lfloor\beta n\rfloor$. The binomial estimate makes both (3) and the missing-column term exponentially small. Thus $b_x<l$ for every $x$ eventually. Since $\epsilon$ is arbitrary,
$$
L\le 3^n\exp(o(n)).
$$
The rate is attained by restricting the full-target construction. This does not handle deletion of a constant fraction of columns at low state density.
