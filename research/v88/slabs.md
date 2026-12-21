# V88 · The dimension of low-rank families on the six pairs

SLABS-088, FAMILY-088 and LIMIT-088. Hand results for independent review. The test here concerns [the three links and a common label](links.md), including linear maps of unbounded complexity and their algebraic limits.

**Main counting result.** A matrix on ternary strings of length $n$ must be zero unless its two indices differ in every coordinate. Write $N=3^n$, $M=2^n$. If $1\le s\le N$ and $s/N\to0$, then the variety of these matrices of rank at most $s$ has dimension
$$
 (1+o(1))sM.
$$
The lower bound simply keeps $s$ rows. The upper bound uses a rank inequality that also works for other alphabet sizes, then counts a small number of coordinate entries that determine the matrix.

**Consequence.** If the center of the three-link source is within a factor tending to one of the minimum dimension, then the product of the two observer dimensions has to be at least $(4-o(1))$ times the product of the two minimum dimensions. The factor four is a necessary bound. We have no matching construction. We also obtain a finite bound on the center when both observer ratios are small. The bounds apply to approximations in a fixed format. A constant factor in dimension is insufficient to separate log prices in the limit.

## 1 · A rank inequality for groups of rows and columns

Fix an alphabet of size $l\ge2$ and let $D=l-1$. Consider an arbitrary matrix $A$ over a field. Give each row and each column a string of $k$ letters as a label. Labels may repeat or be absent. Force zero whenever the labels agree in **any** coordinate. Let $a_u$ be the rank of the rows with label $u$ against all columns, and $b_u$ the analogous column rank. Then
$$
 \boxed{\sum_{u}(a_u+b_u)\le (D^k+1)\operatorname{rank} A .}\tag{1}
$$
This is sharp. A single nonzero row meeting all $D^k$ compatible groups gives equality.

We prove a stronger statement allowing a degenerate bilinear pairing of spaces $X,Y$ of dimensions $x,y$ and rank $r$. For each of $k$ positions we have $l$ subspaces on each side. At each position require that the intersection over the $l$ letters is zero on each side and that the two subspaces for the same letter are orthogonal. Intersect the respective subspaces along a word $u$ to get $X_u,Y_u$. Then
$$
 \sum_u(\dim X_u+\dim Y_u)\ \le\ D^k(x+y-r)+r . \tag{2}
$$
For $k=0$ the two intersections are $X,Y$. For the matrix application take a rank factorization and the induced nondegenerate pairing in dimension $\operatorname{rank} A$. Use the spans of the row factors and column factors at each given letter and position. Their intersections over letters are zero. Indeed, any vector common to all the row spans pairs to zero with every column factor, which together span the opposite space. The same holds in reverse. Each word span is contained in the corresponding intersection. This proves (1) from (2).

### A subspace calculation

For subspaces $P_1,\ldots,P_l$ put $S=\sum_iP_i$, $T=\bigcap_iP_i$ and $d(U,V)=\dim(U+V)-\dim(U\cap V)$. Then
$$
 \sum_{i<j} d(P_i,P_j)\ge(l-1)(\dim S-\dim T).\tag{3}
$$
Here are details. For any further space $Q$ inside $S$ containing $T$, the sum of its distances to the $P_i$ is at least $\dim S-\dim T$. Indeed the images of the $P_i$ in $S/Q$ span it, and the codimensions of $Q\cap P_i$ in $Q$ sum to at least the codimension of their intersection $T$. Add these two bounds.

Induct on the list length, starting with one. When adding an arbitrary $Q$, let $\Delta$ be the increase in $\dim S-\dim T$ from the old list. For each old $P_i$,
$$
 d(Q,P_i)=\Delta+d\big((Q\cap S)+T,P_i\big).
$$
This follows by first intersecting $Q$ with $S$ and then adding $T$. The loss in distance is $\dim Q-\dim(Q\cap S)$ plus $\dim T-\dim(T\cap Q)$, precisely $\Delta$. The new distances therefore add at least the old range $\dim S-\dim T$ plus the old list length times $\Delta$. This proves (3).

### One position

Write $X_i,Y_i$ for the subspaces at that position, $a=\sum\dim X_i$, $b=\sum\dim Y_i$, and $r_{ij}$ for the rank of the restricted pairing on $X_i,Y_j$. We will use
$$
 a+b\le D(x+y-r)+r,\qquad
 a+b-\frac1D\sum_{i\ne j}r_{ij}\le D(x+y-r).
 \tag{4}
$$
For the first inequality pass to the two quotients by the left and right kernels. The projected dimensions for each letter sum to at most $r$ by orthogonality. Intersections with the left kernel have total dimension at most $D(x-r)$ since they have zero common intersection. The analogous right sum is at most $D(y-r)$. Add the three bounds.

For the second inequality put $P_i=Y_i^\perp\subseteq X$. Then $X_i\subseteq P_i$. Use the notation $S,T$ of (3). The rank $r_{ij}$ is the dimension of the image of $X_i$ in $X/P_j$. Replacing $X_i$ by $P_i$ increases this by at most
$$
 e_i=\dim P_i-\dim(X_i+T).
$$
The sum of the resulting image dimensions over ordered pairs $i\ne j$ is the left side of (3). Hence
$$
 \frac1D\sum_{i\ne j} r_{ij}
 \ge \dim S-\dim T-\sum_i e_i
 \ge \dim S-\sum_i\dim P_i+a .
 \tag{5}
$$
The last step uses $\sum_i\dim(X_i\cap T)\le D\dim T$.

Let $R$ be the right kernel and put $c_i=\dim(Y_i\cap R)$. In $Y/R$ let $H$ be the intersection of the images of the $Y_i$, with dimension $h$. Then $\dim S=x-h$ by annihilator duality, and $\dim P_i=x-\dim Y_i+c_i$. In the inverse image of $H$, of dimension $y-r+h$, the intersections with $Y_i$ have dimensions $c_i+h$ and share only zero. Thus $\sum_i c_i+h\le D(y-r)$. Substitution into (5) proves the second inequality of (4).

### Induction on positions

For every $i\ne j$ restrict the remaining positions to $X_i,Y_j$. Intersecting with these spaces preserves the common-zero and orthogonality conditions, even when the new pairing has a kernel. Sum (2) for the $k-1$ remaining positions over the ordered pairs, then divide by $D$. Every word on either side is counted exactly $D$ times before division. With $R'=\sum_{i\ne j}r_{ij}/D$ the result is bounded by
$$
 (D^{k-1}-1)(a+b-R')+a+b\le D^k(x+y-r)+r
$$
by (4). This finishes the rank inequality.

## 2 · Parameter count for ternary matrices

Work over an algebraically closed field of arbitrary characteristic. Let $d_n(s)$ be the dimension of the affine variety of rank at most $s$ matrices supported on $\mathcal E$ as at the start. Use $B=NM$ and $\tau=s/N$. For each integer $0\le k\le n$,
$$
 \boxed{ sM\ \le\ d_n(s)\ \le\
 sM\left[1+2^{-k}+\left(2(2^k+1)^2\tau\right)^{1/3}\right].}\tag{6}
$$
We can also cap the upper bound by $B$. For the lower bound choose any $s$ rows and put all their $sM$ entries in freely.

**Rectangles.** For row and column sets $U,V$, let $e(U,V)$ count their edges. Then
$$
 e(U,V)\le B\left(\frac{|U|}{N}\frac{|V|}{N}\right)^{2/3}.\tag{7}
$$
For one coordinate this is the [V87 norm inequality](../v87/seam.md) on the off-diagonal matrix, with norm $(8/3)^{1/3}$ from $\ell^{3/2}$ to $\ell^3$. For multiple coordinates apply induction on the suffix to each allowed first-letter pair and use the one-coordinate inequality on the arrays of slice sizes raised to $2/3$. The constants multiply and $(8/3)^{n/3}=B/N^{4/3}$. Thus the estimate uses ordinary counts, independent of the matrix field.

**Counting entries.** Consider any allowed matrix of rank at most $s$. Choose independent spanning rows $I$ and columns $J$. Their intersection is invertible when the rank is positive. All entries are rational functions of the entries in these rows and columns, by multiplying the column matrix, the inverse intersection and the row matrix. The zero matrix is immediate.

Label by the first $k$ letters. For each column label $u$ let $T_u$ be its column group. In the submatrix $I\times T_u$ choose $b_u$ spanning rows and $b_u$ spanning columns $J_u$. Its rank really is $b_u$ because the rows of $I$ span every row even before restriction. Recording these rows on $T_u$ takes at most $b_u M/2^k$ entries, since a fixed row has that many or zero allowed columns in this group. Record the remaining needed entries of $I\times J_u$ as well. The same inverse-intersection formula recovers the submatrix, with no division required for a zero-rank group. Thus all of $I$ is determined using at most
$$
 (M/2^k)\sum_u b_u+e(I,\cup_u J_u)
$$
entries. Apply the transposed argument to the columns $J$, using row groups and the ranks $a_u$. Put $a=\sum a_u,b=\sum b_u$. By (1), $a+b\le(2^k+1)s$. By (7) the two extra counts together are bounded by
$$
 \frac{B\,s^{2/3}}{N^{4/3}}\,(a^{2/3}+b^{2/3})
 \le \frac{B\,s^{2/3}}{N^{4/3}}\,2^{1/3}((2^k+1)s)^{2/3}.
$$
Adding the first terms proves (6). There are finitely many ranks and pivot choices. On each such piece the recorded coordinates determine the matrix by rational formulas, so the closure of that piece has at most the indicated dimension. Pivot rows and columns need not be disjoint across the two counts.

As $\tau\to0$, taking $k=\lfloor\log_2(1/\tau)/5\rfloor$ gives
$$
 d_n(s)=s M\big(1+O(\tau^{1/5})\big).
$$
Indeed $k\le n$ for $s\ge1$ and both error terms have that order. This counts algebraic parameters. In particular it is different from counting the number of nonzero entries of a single matrix.

## 3 · Why dimension matters even for limits

Use the sizes $g,p,q,c$, the ratios $\lambda,\mu,\nu$ and $K=gc$ from [the observer test](observer.md). For an arbitrary tensor in the target format let $F$ send a test on the $B$ center coefficients to the resulting $N$ by $N$ matrix. For all restrictions of the source and their Zariski limits, and integers $1\le r\le\min(p,q)$, we have
$$
 \dim\{u:\operatorname{rank}F(u)\le K r\}\ge B-g(p-r)(q-r).\tag{8}
$$

For a restriction, each test gives $g$ matrices of size $p$ by $q$ by pulling back through the center, as in [spare §3](spare.md). If all have rank at most $r$ the output rank is at most $gcr$. The variety imposing these input ranks has codimension $g(p-r)(q-r)$. For one block this follows by counting free entries in $r$ rows and $r$ columns on a chart with an invertible $r$ by $r$ minor. The smaller ranks have lower dimension. Pullback by a linear map cannot increase this codimension here. Indeed the varieties are homogeneous cones and meet at zero. Intersect with the image by the dimension theorem and add the kernel dimension. Equivalently intersect the graph of the map with the product of test space and the cones.

For the limit assertion, the locus of $F$ where the dimension is at least a given positive integer is closed. Projectivize the nonzero tests. The rank conditions are minors homogeneous in the tests. The incidence family is projective over $F$, so its fiber dimension is upper semicontinuous. Equivalently the claimed dimension holds precisely when each linear test subspace of dimension $g(p-r)(q-r)+1$ has a nonzero solution, when this dimension is at most $B$. For each fixed subspace it is a projective existence condition. If the bound in (8) is nonpositive it is automatic.

For the six pairs, $F$ identifies the center tests with the entire coordinate space on $\mathcal E$. Set $s=Kr\le N$, $\tau=s/N$. Then (8) and (6) give the **finite test**
$$
 \boxed{
 1-\lambda(1-\tau/\mu)(1-\tau/\nu)
 \ \le\ d_n(s)/B\
 \le\ \tau\left[1+2^{-k}+\left(2(2^k+1)^2\tau\right)^{1/3}\right].}\tag{9}
$$
In this formula $k$ can be chosen independently of $r$. The preimage argument uses the full set of center outputs and the separately rank-bounded $g$ blocks. Counting center slots alone would lose the determinantal codimension.

## 4 · Quantitative consequences

**Asymptotic obstruction.** If $\lambda\to1$ and $\mu\nu$ stays bounded, then
$$
 \frac1\mu+\frac1\nu\le1+o(1).
 \tag{10}
$$
Indeed $K^2=g\mu\nu N/(\lambda M)$ and $g\le K$, so $K/N\le\mu\nu/(\lambda M)\to0$. Take $r$ so that $\tau$ is the first positive multiple of $K/N$ at least $\sqrt{(\lambda-1)+K/N}$. Then $\tau\to0$, $(\lambda-1)/\tau\to0$ and $r\le\min(p,q)$ eventually since $\mu,\nu\ge1$. Divide (9) by $\tau$ and apply the parameter estimate of §2. This gives (10). By considering any subsequence with bounded product we get $\liminf\mu\nu\ge4$ with **no** boundedness assumption when $\lambda\to1$.

**A uniform finite check.** For $n\ge11$ every such recovery, even in the closure, satisfies
$$
 \lambda\,(\mu\nu)^{1/249}>1.000649 .\tag{11}
$$
If $\mu\nu\ge2$ this follows from $1.000649^{249}<2$. Otherwise $K/N\le2/M<0.001$, so there is an allowed $r$ with $0.003\le\tau\le0.004$. In (9) choose $k=2$. Then
$$
 \lambda\,\frac{(1-\tau/\mu)(1-\tau/\nu)}{(1-\tau)^2}
 \ \ge\ \frac{1-\tau(5/4+(50\tau)^{1/3})}{(1-\tau)^2}
 \ >\ 1.000649.
$$
For the strict inequality clear the denominator. The difference is concave in $\tau$, and both endpoints pass by cubing positive rational numbers. The log derivative of $1-\tau/u$ with respect to $\log u$ is $\tau/(u-\tau)\le1/249$ for $u\ge1$. Integrate from one for both ratios to obtain (11).

In particular for any $\mu,\nu\to1$ the center ratio has lower limit at least $1.000649$. With both ratios **exactly** one, the other [observer proof](observer.md) is much stronger. Here the point is to allow nonzero slack, including limits of dense maps. The finite estimate is deliberately conservative.

**Handoff.** [The checks](checks.md) exercise the degenerate pairing in (4), the matrix count by reconstructing the two strips, the graph profile and the constants. The highest priorities for review are the averaging over off-diagonal children in (2), recovery of each strip using only the allowed entries, and the codimension argument in (8). None of the estimates rules out all three dimension ratios growing subexponentially. This is the regime relevant to comparing log prices exactly.
