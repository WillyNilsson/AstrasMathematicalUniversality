# The two-error determinant calculation

[Statement](volume.md) · [Column packing](volumepack.md) · [Formal scope](volumechecks.md)

## 1 · An integer volume test

Let $R=A+E$ be a nonsingular integer matrix of order $D$. Suppose $|E_{ij}|\le e_i$ and $|A_{ij}|\le e_i Q$ for $e_i\ge0$ and $Q\ge1$. Then

$$
 1\le|\det R|\le(2\sqrt D)^D \left(\prod_i e_i\right) Q^{\operatorname{rank}A}.
$$

Expand in the rows. A nonzero term uses at most $\operatorname{rank}A$ rows of $A$ because those selected rows are independent. Hadamard gives at most $(\sqrt D)^D(\prod_i e_i) Q^{\operatorname{rank} A}$ per term. There are $2^D$ choices. This loses a factor of two per row but does not require estimating individual singular values.

Suppose $D=2^r$ and the low-rank multiplier is

$$
 L_{ij}=\sum_{s=1}^m u_s(i)v_s(j),\qquad
 |u_s(i)|, |v_s(j)|\le 2^{2H}.
$$

These bounds allow each factor to be a product of two local weights. When $m\le D$ we have $\operatorname{rank} L\le m$ and $|L|_{\max}\le2^{r+4H}$. If $A$ is obtained by multiplying each row of $L$ by a scalar of size at most $2^h$ and the resulting error is at most $2^{h-k}$, take $e_i=2^{h-k}$ and $Q=2^{k+r+4H}$. Taking binary logarithms gives

$$
 2kD\le (2+r+2h)D + 2(k+r+4H)m. \tag{1}
$$

This necessary inequality is automatic if $m>D$ as well.

## 2 · The sign and coefficient inputs

Restrict the entries $(i,i,j,j)$ to a subcube of $r\le n$ bits by fixing all other bits to zero in the convention of [the statement](volume.md). Write $C_{ij}=\kappa^{|i\cap j|}$, identifying bit strings with subsets. The equations are

$$
 1=C_{ij} L_{ij}+2^k Z_{ij}+E_{ij},\qquad |E_{ij}|\le2^{-k}.
$$

Multiply by $V_{ij}=\kappa^{|i\setminus j|}$. Then the integer matrix $R_{ij}=V_{ij}(1-2^k Z_{ij})$ is the sum of $\kappa^{|i|}L_{ij}$ and $V_{ij}E_{ij}$, as in §1 with $h=br$.

To check nonsingularity use $V$ and its left multiplier $U$, the $r$-fold Kronecker powers of

$$
 \begin{pmatrix}1&1\\ \kappa&1\end{pmatrix},\qquad
 \begin{pmatrix}1&-1\\ -\kappa&1\end{pmatrix}
$$

respectively. Then $UR=(1-\kappa)^r I+2^k Z'$ with $Z'$ integral. As soon as $2^k\nmid(1-\kappa)^r$, remove the common power of two. The remaining matrix is the identity modulo two. Hence $R$ is nonsingular and (1) holds. The divisibility condition cannot simply be deleted. At $\kappa=5$, $r=1$, $k=2$, $V$ is congruent to the singular all-ones matrix.

For $k\ge(2b+3)r$ the condition holds since $0<|1-\kappa|^r\le2^{(b+1)r}<2^k$ for $r\ge1$. Also $2+r+2br\le k$. Thus (1) implies

$$
 m\ge \frac{2^r k}{2(k+r+4H)}\ge\frac{2^r k}{4k+8H}.
$$

Use $r=n$ at high precision and $r=\lfloor n/(2b+3)\rfloor$ at the lower precision in the statement.

## 3 · The binary pair input

Read the entries $(i,j,i,j)$, where now $i,j$ are restricted to **any** family of $D=2^r$ words of diameter less than $k$ for Hamming distance $t_{ij}$. At a matched bit the source coefficient is one. At a mismatch it is two. The target is the identity. Thus

$$
 [i=j]=2^{t_{ij}}L_{ij}+2^k Z_{ij}+E_{ij}.
$$

After division the integer matrix $R_{ij}=[i=j]-2^{k-t_{ij}}Z_{ij}$ is the identity modulo two. It differs from $L$ by at most $2^{-k}$ at each entry. Apply (1) with $h=0$. No assumptions on entries of the original certificate away from this slice were needed.

## 4 · Keeping almost the entire cube

For $k\ge n\ge2$ take $r=n-1$. This gives $2^r=N/2$ and diameter at most $n-1$, and in the sign case $2^k\nmid 2^r$. In both cases $h=0$ and $2k-2-r\ge k/2$. Consequently

$$
 m\ge\frac{Nk}{8(k+r+4H)}\ge\frac{Nk}{32(k+H)}.
$$

We also have $m\ge1$. Continue with [the matching construction](volumepack.md).
