# V87 · Determinants, prime losses and a global volume bound

VOLUME-087. Proof draft for independent review. This argument can be read independently of the minimization in [line.md](line.md). A shorter route to the original question is to compare the **coefficient of the first power of the scale** in OpenAI's tensor loss with the **logarithmic determinant** in the published Claude-assisted proof.

## 1 · A determinant with matrix arguments

Use a nonzero integer array $T$ at $m+1$ ordered points of a line, $m\ge1$. Group legs at coincident points. Take a minimal rational matrix product representation

$$
T_{a_0\ldots a_m}=A_{0,a_0}\cdots A_{m,a_m},
\quad A_{j,a}:\mathbb Q^{r_{j+1}}\to\mathbb Q^{r_j},
\quad r_0=r_{m+1}=1 .
$$

The interior dimensions are the ranks across successive cuts. The representation can be obtained by taking the span of the columns of each cut matrix. Assume that **each** list $A_a$ of size $r$ by $s$ satisfies

$$
\frac{\dim \sum_a A_a U}{r}\ \ge\ \frac{\dim U}{s}
\quad\text{for all subspaces }U\subseteq\overline{\mathbb Q}^{\,s}.
\tag{1}
$$

Equivalently, if $U$ is tested on the right and $V$ on the left with $V^\mathsf t A_a U=0$ for every $a$, then $\dim V/r+\dim U/s\le1$. This is a real restriction on the tensors covered. For a square list it is the no-shrunk-subspace condition. An invertible combination suffices in the square case but is not necessary.

Let $B$ be the least common multiple of the $r_j$. Choose $R=Bt$ with $t\ge\max(1,B-1)$. For every physical label at site $j$ introduce an independent matrix of indeterminates $X_{j,a}$ of size $R/r_j$ by $R/r_{j+1}$. Define

$$
\Phi_R(T)=\det\left(\sum_{\mathbf a}T_{\mathbf a}
       X_{0,a_0}\cdots X_{m,a_m}\right)
   =\prod_{j=0}^m \det\left(\sum_a A_{j,a}\otimes X_{j,a}\right).
\tag{2}
$$

The product identity follows by multiplying square matrices of size $R$. Write $C_R(T)$ for the positive greatest common divisor of the coefficients of this integer polynomial. We will prove nonvanishing. Define $V_j(T)$ as the square root of the sum of squares of **all maximal minors** of the cut matrix just before $j$. Equivalently it is the product of its $r_j$ nonzero singular values.

**Proposed theorem.** Under (1), the following purely arithmetic inequality holds,

$$
\boxed{\displaystyle
\frac{\log C_R(T)}R
\ \le\ \min_{1\le j\le m}\frac{\log V_j(T)}{r_j}
\ \le\ \log\|T\|_F-\tfrac12\log\max_j r_j .}
\tag{3}
$$

The left side is independent of the allowed $R$. Moreover any family of local tensor values $P_{p,\lambda}$ obeying the three rules of [line.md, §1](line.md) with $|\cdot|_p$ normalized by $|p|_p=1/p$ satisfies

$$
H(T)=\sum_{j=1}^m\ell_j\log r_j,\qquad
D_p(T):=\lim_{\lambda\downarrow0}\frac{H(T)-P_{p,\lambda}(T)}{\lambda}
  =\frac{\log p}{R}\nu_p(C_R(T)).
\tag{4}
$$

Here $\ell_j$ are the successive distances and $H$ is any geometric value obeying the same rules with trivial valuation. There is also the finite-scale bound $H(T)-P_{p,\lambda}(T)\le\lambda D_p(T)$. Thus (3) recovers a case of the simultaneous adelic comparison and sharpens the norm on the right in that case. No general theorem about existence of tensor values is needed for (3).

## 2 · Two local descriptions of the same number

For a single list define its local cost $d_p(A)$ as the largest value

$$
\frac{\nu_p(\det P)}r+\frac{\nu_p(\det Q)}s
\quad\text{with}\quad B_a=P^{-1}A_a Q^{-1}\text{ integral at }p
\tag{5}
$$

over invertible rational $P,Q$ of sizes $r,s$. Individual costs may be negative for rational cores. We show that this is exactly $1/R$ times the minimum coefficient valuation of the corresponding determinant in (2).

First recall the matrix blow-up theorem. A square list of size $B$ over an algebraically closed field with no shrunk subspace admits an invertible combination with matrix coefficients, and coefficients of size $t$ suffice for every $t\ge B-1$ if $B\ge2$. The size-one assertion is immediate. See [Ivanyos, Qiao and Subrahmanyam, §1][iqs] for the equivalence and [Derksen and Makam, Theorem 1.8][dm] for the size. For the rectangular list, replace each entry by an independent block of size $B/r$ by $B/s$ in the following sense. The enlarged matrix space consists of $\sum_a A_a\otimes Y_a$ for arbitrary such $Y_a$. It has no shrunk subspace by (1). Indeed for any zero pair, span the projections of the left and right tests onto the original coordinate spaces in their separate copy positions. These spans are an original zero pair because the blocks of coefficients are independent. The original test dimensions in the enlargement are bounded by $B/r$ and $B/s$ times their respective projection-span dimensions. Apply the square theorem and regroup the blocks. This proves nonvanishing over characteristic zero.

Any feasible (5) is bounded by the coefficient valuation divided by $R$, on factoring $P,Q$ out of the determinant. The objective lies in a discrete subgroup and feasible choices exist, so the maximum is attained. The reduced list $\bar B_a$ at a maximum still satisfies (1) over $\overline{\mathbb F}_p$. Otherwise a violating zero pair can be chosen over $\mathbb F_p$. Maximize the dimension sum with the stated weights. For two maximizing pairs, taking sum on the left and intersection on the right, or vice versa, preserves maximality by the dimension formula. Thus the maximizing pair with largest left space and smallest right space is unique, hence fixed by Frobenius. After integral invertible basis changes a block of $i$ rows and $h$ columns is divisible by $p$ with $i/r+h/s>1$. Divide those rows by $p$ and multiply the complementary $s-h$ columns by $p$. Integrality remains and the objective increases by $i/r-(s-h)/s>0$.

Apply the same square theorem to this reduced list. Its determinant polynomial has a nonzero coefficient modulo $p$ for the **same** allowed $R$, which proves the equality in (5) with the normalized minimum coefficient valuation. Gauss's lemma for products gives

$$
\frac{\nu_p(C_R(T))}{R}=\sum_j d_p(A_j).
\tag{6}
$$

This also proves independence of $R$ prime by prime. These are determinant and lattice facts. We make no priority claim for the valuation optimization or for the blow-up criterion.

## 3 · Why this computes the derivative

Write $P_j,Q_j$ for maximizing factors at each site. The cores $B_{j,a}$ are integral at $p$. The intermediate matrices $Q_{j-1}P_j$ can be used as wires between consecutive sites. At the two exterior spaces the scalar factors $P_0,Q_m$ are retained as scalar multipliers. With trivial valuation this gives $H(T)\le\sum_j\ell_j\log r_j$. At a finite prime a wire with Smith valuations $b_i$ has value

$$
\ell\log\sum_i p^{-\lambda b_i/\ell}
  =\ell\log r-\lambda(\log p)\sum_i b_i/r+O(\lambda^2).
$$

This follows by integral Smith elimination and the scalar and diagonal rules. Summing, including the exterior scalars, gives

$$
P_{p,\lambda}(T)\le\sum_j\ell_j\log r_j
             -\lambda(\log p)\sum_j d_p(A_j)+O(\lambda^2).
\tag{7}
$$

For the reverse inequality supply a unit wire of dimension $R/r_j$ on each edge. At each site contract the physical label with the coefficient matrices $X_{j,a}$ in (2), keeping the two exterior indices of size $R$. The normalized determinant polynomial after removing its content is nonzero modulo $p$. Choose integral entries in an algebraic extension attaining valuation $\nu_p(C_R)$ by evaluating the reduction over the infinite residue field $\overline{\mathbb F}_p$ and lifting. This use of an extension avoids confusing a nonzero polynomial with a nonzero function on $\mathbb F_p$. The resulting endpoint matrix has value at least

$$
L\log R-\lambda(\log p)\,\nu_p(C_R)/R,
\qquad L=\sum_j\ell_j .
$$

This is Smith elimination followed by the arithmetic-geometric mean inequality. Subtract the auxiliary cost $\sum_j\ell_j\log(R/r_j)$. The same contraction with trivial valuation attains the upper bound for $H$. This proves (4) and the finite-scale estimate, using (6) and (7). No termwise differentiation of an infinite prime sum is involved.

## 4 · An independent global proof by volumes

Here is a short lattice argument to avoid assuming the adelic comparison that we want to test.

**Lattice lemma.** Let $X,Y$ be Euclidean lattices of dimensions $s,r$ and suppose a list of linear maps $A_a:X\to Y$ preserves the lattices, has operator norms at most $M>0$, and satisfies (1) on rational subspaces. Then

$$
\frac{\log\operatorname{covol}Y}r-
\frac{\log\operatorname{covol}X}s\le\log M .
\tag{8}
$$

For a rational subspace $U$ use its full induced lattice and degree $d(U)=-\log\operatorname{covol}(U)$, with $d(0)=0$. Use quotient metrics and quotient lattices for quotients, so degrees add in exact sequences. For a real threshold $t$, maximize $d(U)-t\dim U$ over rational subspaces of $X$, and call a maximizer $U_t$. Maxima exist, since the nonzero wedges representing fixed-rank primitive lattices form a discrete family in a Euclidean exterior power. The maximum function is a piecewise linear envelope of at most $s+1$ relevant lines. Its derivative away from breakpoints is $-\dim U_t$. All rational quotients of $U_t$ have degree at least $t$ times their dimension by comparison with their kernels.

For $Y$ take a maximizer $W$ at $t-\log M$, of largest possible dimension. Every nonzero rational subspace of $Y/W$ has degree strictly less than $(t-\log M)$ times its dimension by lifting it to a larger subspace. Thus each $A_a$ maps $U_t$ into $W$. Indeed a nonzero composite to $Y/W$ induces an injective map from a quotient of $U_t$ to its image. The quotient operator norm is at most $M$, so the full induced image lattice has degree at least the degree of the quotient minus its rank times $\log M$. Saturating the image can only increase the degree. This contradicts the strict inequality in the quotient.

It follows from (1) that $\dim U_t/s\le\dim W/r$. Integrate from a sufficiently negative threshold to a sufficiently positive one. At the top the two maximum functions vanish. At the bottom the whole spaces maximize. After shifting the second threshold by $-\log M$, the result is $d(X)/s\le d(Y)/r+\log M$, proving (8).

For each rational core separately, choose maximizing $P_p,Q_p$ in (5), using the identity at almost every prime. Indeed away from finitely many primes the entries are integral and a nonzero coefficient in (2) is a unit. Glue the local output lattices $P_p\mathbb Z_p^r$ and input lattices $Q_p^{-1}\mathbb Z_p^s$ to full rational lattices by intersection with the respective rational spaces. To see the asserted localizations, sandwich all choices between $b\mathbb Z^d$ and $b^{-1}\mathbb Z^d$ for a common positive integer $b$ and use the Chinese remainder theorem on the finite quotient. The maps preserve these lattices. Relative to standard coordinate volumes the difference in (8) on the left is exactly $\sum_p d_p(A)\log p$, by the determinant formula for index. Giving the spaces arbitrary real inner products adds the corresponding difference of normalized log volumes of their coordinate bases.

Now fix a cut $j$. For each bond $i\le j$ use the prefix map $L_i$ into the physical prefix array to give its space the metric $L_i^\mathsf t L_i$. Every site to the left of the cut has each slice of operator norm at most one, since the squared norms of all the slices sum to the squared input norm. For $i\ge j$ use the quotient metric $(R_i R_i^\mathsf t)^{-1}$ from the suffix map $R_i$ onto the bond. Every site to the right of the cut has the same contraction property, by the minimum-norm lift through the suffix map. Both outer scalar spaces have their ordinary norm. At cut $j$ the two metrics are deliberately used separately, the prefix metric for the input to site $j-1$ and the suffix metric for the output of site $j$.

Apply (8) with $M=1$ at every site and sum. All real coordinate volume terms telescope except for the discrepancy at cut $j$. Moving that discrepancy to the right gives

$$
\sum_{p,i} d_p(A_i)\log p
\ \le\
\frac{\log\det(L_j^\mathsf t L_j)+\log\det(R_j R_j^\mathsf t)}{2r_j}
=\frac{\log V_j(T)}{r_j}.
$$

The equality follows from Cauchy–Binet since the cut matrix is $L_j R_j$. Equation (6) gives the first inequality of (3). Apply the arithmetic-geometric mean inequality to the squared singular values of a cut of maximal rank for the second. This proof uses neither existence nor uniqueness of any tensor functional.

## 5 · Checks on the interpretation

For a square nonsingular matrix $T$ one may take identity and $T$ at the two sites. Formula (4) gives $D_p=(\log p)\nu_p(\det T)/r$. In (3) the first inequality is equality. For an arbitrary rectangular matrix substitute its full-rank factorization. At both ends (5) measures the normalized minimum valuation of maximal minors, so $C_R(T)=g_r(T)^{R/r}$ where $r$ is its rank and $g_r(T)$ is the positive greatest common divisor of its maximal nonzero minors. For instance $T=[2]$ and $R=2$ give content four. The normalized quantity is $\log g_r(T)/r$.

A shared label with $r$ values repeated along the line attains both bounds of (3) with zero on the left and $\|T\|_F=\sqrt r$. Multiplying all entries by a nonzero integer $b$ adds $\log|b|$ to every term. The rank correction in (3) is therefore sharp for this class.

The determinant in (2) has a practical limitation. Its size may be large and computing its coefficient content directly may be expensive. Existence of a bounded witness does not imply that expanding it is a useful algorithm.

[iqs]: https://arxiv.org/abs/1512.03531v6
[dm]: https://arxiv.org/abs/1512.03393v1
