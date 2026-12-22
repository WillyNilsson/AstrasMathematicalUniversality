# V88 · What dense linear maps can hide in extra center slots

SPARE-088. Hand proof over any field. We use [the three links and optional common label](links.md) of sizes $p,q,c,g$, with the same $N=3^n,M=2^n,B=6^n$. There is **no** list-size hypothesis. A simple test already separates exact linear recovery from the assignment calculation.

## 1 · Statement

Set $m=\min(p,q)$ and $D=gpq-B$, the number of spare slots at the center. Here $D$ is a dimension, distinct from the log cost in [links](links.md). If (1) there produces the six-pair tensor in $n$ copies, then for every integer $1\le r\le m$
$$
\boxed{r(B-rgcN)\le (m-r)D .}\tag{1}
$$
In particular at $D=0$ we need $gc\ge M=2^n$, even if both observers use fully dense maps. For the unit right angle the source bill then satisfies
$$
 b+\sqrt2\big(G/2+C\big)\ge b+k/\sqrt2=2.281888\ldots
$$
in the log-rate notation of [links §1](links.md). This is above even the price of sending the two reports separately. The conclusion depends on the exact center budget, which the separate-report construction exceeds.

A second consequence is a lower bound on **absolute** excess when $g=1$, $p,q=(1+o(1))\sqrt B$ and $c=(1+o(1))\sqrt{N/M}$. In (1) take $r=\lfloor M/(2c)\rfloor$. This tends to infinity and $r/m\to0$, so
$$
 D\ge (1-o(1))\frac{BM}{4cm}=(1-o(1))\,\frac{4^n}{4}.
$$
The fraction $4^n/6^n$ tends to zero. This argument allows an overhead that is invisible on the log scale. In particular it does not separate the asymptotic price.

## 2 · Two rank observations

**Matching subcubes.** A matrix on ternary words supported on $\mathcal E$ with rank at most $s$ has at most $Ns$ nonzero entries. Choose two of the three colors in each coordinate, using the same two choices on the rows and columns. In that submatrix the only possible nonzero entries are on a permutation diagonal, since the other symbol is forced in every coordinate. Their number is bounded by the matrix rank. Each allowed pair occurs in **exactly one** of the $3^n$ submatrices. This proof works in any characteristic.

**Restricting a matrix of variables.** View the center coordinates as a matrix space $\mathcal A=K^{m\times v}$, where $v=g\max(p,q)$. For an $m$ by $r$ matrix $U$ let
$$
 \pi_U:\mathcal A^*\longrightarrow (K^{r\times v})^*,\qquad
 f\longmapsto (Y\mapsto f(UY)).
$$
If $U$ is a matrix of independent indeterminates, calculate over the rational function field in its entries. Every fixed subspace $H\subseteq\mathcal A^*$ satisfies
$$
 \dim \pi_U H\ge (r/m)\dim H .
 \tag{2}
$$
Indeed, a matrix for a basis of $H$ has $\dim H$ independent coordinate columns. On selecting $r$ of the $m$ rows of variables uniformly, the expected number of these columns retained is $(r/m)\dim H$. For some selection the rank is at least that large. Its nonzero minor witnesses a polynomial minor of the same size for $U$. There are finitely many subspaces over the *base* field used below, even though we shall determine which of them to use only after taking generic $U$.

## 3 · Applying both observations at once

After the observer maps, testing the center with a coefficient array $A$ gives a matrix of report coefficients
$$
 \Phi(A)=\sum_{h=1}^g\sum_{z=1}^c X_{hz} A_h Y_{hz}^{\mathsf T}.
$$
Here $A_h$ is $p$ by $q$, and the columns of $X_{hz},Y_{hz}$ are precisely the output vectors on the corresponding observer inputs. Transpose the setup if necessary so $m=p$, and concatenate the $A_h$ horizontally. Exact recovery means the range of $\Phi$ contains the **whole** coordinate space on $\mathcal E$, since the requested center labels are independent.

Write $f_e$ for the coordinate functional of $\Phi$ at $e$. Let $W$ be the span of **forbidden** coordinate functionals, of dimension $d$. The $B$ allowed $f_e$ are independent modulo $W$, by testing on matrices mapping to each individual allowed unit. Hence $d\le gpq-B=D$.

Take the same generic $U$ for all blocks. Call $e$ lost if $\pi_U f_e\in\pi_U W$. For the set $S$ of lost allowed pairs put $H=W+\langle f_e:e\in S\rangle$. This is one of the finitely many subspaces specified by subsets of the original coordinates. By (2)
$$
 \frac r m (d+|S|)\le\dim\pi_U H=\dim\pi_U W\le d .
$$
Thus $r|S|\le(m-r)d$.

In the common nullspace of $\pi_U W$, each functional for an allowed pair outside $S$ is nonzero as a functional **on that space**. Over the infinite rational function field a finite union of proper linear subspaces cannot fill the space. Choose one $Y$ where all these functionals are nonzero simultaneously. If none are required take zero. The report matrix $\Phi(UY)$ is supported exactly on the surviving pairs and has rank at most $rgc$, since each product uses a block of rank at most $r$. The matching subcubes give $B-|S|\le rgcN$, proving (1).

Passing to the rational function field is legitimate even when the original coefficient field is finite. The original matrix identities persist, and ranks of constant matrices are unchanged by extension. The proof does not require the generic test to be an available local operation in the base field.

## 4 · An assignment that cannot be implemented

Take two copies. Let $g=1,p=q=6,c=3$. The center has precisely $36$ slots. Identify the nine ternary words with $0,\ldots,8$ by their base-three expansions. The following tables use rows for the channels and columns for the two private input indices, starting at zero.
$$
 X=\begin{pmatrix}4&1&5&7&8&3\\6&7&5&2&1&0\\6&4&0&7&8&3\end{pmatrix},
 \qquad
 Y=\begin{pmatrix}3&2&7&6&1&8\\5&0&4&7&3&6\\8&1&0&4&2&3\end{pmatrix}.
$$
For each center slot $(a,d)$ choose the entry $z$ of
$$
 \begin{pmatrix}
 1&2&1&0&2&0\\
 1&1&2&0&2&0\\
 2&1&0&2&0&1\\
 0&0&1&1&1&1\\
 1&2&2&2&1&2\\
 1&0&0&1&0&0
 \end{pmatrix}.
$$
The pairs $(X_{za},Y_{zd})$ give every edge exactly once. All three size tests pass. [The check](../../diagnostics/links88.py) verifies this witness directly. But (1) at $r=1$ demands at least **four** channels. No choice of linear maps in this format can work. A witness channel per slot need not be isolatable when the true expression sums over channels. Four is a necessary number here, with no assertion of sufficiency.

**Handoff.** Test the excess bound against more flexible sources. A sum of blocks with unequal dimensions or an approximation to the exact output requires a separate argument. The exact proof uses the dimension of the forbidden coordinates before restricting the variables. This dimension can jump in an approximation.
