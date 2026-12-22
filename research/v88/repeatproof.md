# V88 · From staged linear tests to a single input for polynomial tests

[Application](repeat.md) · [Observations](repeatobserve.md) · [Formal files](repeatchecks.md)

## 1 · Finite statement

Take $D\in\{-1,0,1\}^X$ on any finite set, with $D_x=1$ for some $x$. For $U\in\mathbb Z^X$ write $U\Rightarrow_m D$ if every integer row of mass at most $m$ killing $U$ also kills $D$. Take positive integers $L,B,k,T$ with $k^kT\le2^B$. Suppose for $0\le i<k$ that
$$
 |U_i|_\infty\le M_i=2^{LB(L+1)^i},\qquad U_i\Rightarrow_{2^{B(L+1)^i}}D.
$$
One explicit integer linear combination $S$ of the $U_i$ satisfies (35) for polynomials of degree at most $k$ with mass at most $T$ **in each homogeneous part**. Its maximum entry in absolute value is at most
$$
 2^{LB(L+1)^k[2+(k+1)(3+2^k(k+2))]} .
$$
The [Lean statement](lean/V88/SameResult.lean) encodes degree $d$ terms by a row on $X^d$ acting on $v^{\otimes d}$. To represent an ordinary polynomial choose one ordering per monomial. This preserves mass.

## 2 · Ordered factors

If a row of mass at most $k^kT$ kills $\bigotimes_i U_i$, replace $U_i$ successively by $D$ starting with the **last** slot. At slot $i$ contract the row against every factor except $i$. Its mass is at most
$$
 k^kT\prod_{j<i} M_j\le 2^B\prod_{j<i} M_j=2^{B(L+1)^i}.
$$
Every later slot already has entry bound one. The contracted row kills $U_i$, so it kills $D$. Thus the ordered product implies $D^{\otimes k}$ at mass $k^kT$.

## 3 · Why one array suffices

Put $H=2^{LB(L+1)^k}$, $b=k^kTH^k+1$ and
$$
 V=\sum_{i=0}^{k-1}b^{2^i}U_i .
$$
For an integer row $h$ on $X^k$ of mass at most $T$, expand
$$
 h\cdot V^{\otimes k}=\sum_{a:[k]\to[k]}
 b^{\sum_j 2^{a(j)}} h\cdot\bigotimes_j U_{a(j)},\qquad [k]=\{0,\ldots,k-1\}.
$$
The sum of absolute coefficients before grouping by exponent is less than $b$. If the total vanishes, every grouped coefficient vanishes, by reduction modulo $b$ followed by division. This works also for signed coefficients.

At exponent $2^k-1$ the choices are exactly the permutations. Indeed, merging any two equal powers of two reduces the summand count by one, and the final distinct powers must number $k$ by uniqueness of binary expansion. Thus there were no merges. The grouped coefficient is the value of the symmetrized row on the ordered product. Its mass is at most $k!T\le k^kT$. Section 2 gives zero on the target, which is $k!\,(h\cdot D^{\otimes k})$. This implies $h\cdot D^{\otimes k}=0$ over the integers.

Every smaller homogeneous degree works as well. Multiply a degree $d$ test by $v_x^{k-d}$, where $D_x=1$. The product still vanishes on $V$ whenever the original test does and has unchanged value on $D$.

## 4 · Different degrees

Set
$$
 Q=k b^{2^k}H+1,\qquad C=TQ^k+1,\qquad S=CV.
$$
Then $|V|_\infty<Q$. For $f=\sum_{d=0}^k f_d$ as in §1 we have $|f_d(V)|<C$. If $\sum C^d f_d(V)=0$, reduction and division give $f_d(V)=0$ for every $d$. Section 3 applies separately. This scalar step accounts for constant terms too. The use of a large scalar costs nothing in the **ordinary** geometry. It would have a cost in a local arithmetic estimate.

For the entry estimate write $A=LB(L+1)^k$. Each of $k,k^kT,T,H$ is bounded by $2^A$. Hence $\log_2 b\le(k+2)A$, $\log_2 Q\le(3+2^k(k+2))A$ and $\log_2(CQ)\le2A+(k+1)\log_2 Q$, as claimed.

## 5 · Why one linear implication alone does not suffice

Take $U=(1,b,b^2)$ and $D=(1,0,1)$, $b\ge2$. Then $U\Rightarrow_{b-1}D$ by successive reductions. But $v_1^2-v_0 v_2$ vanishes on $U$ and equals $-1$ on $D$. Taking a tensor power of just the first substitute can reveal a short relation immediately. This example concerns the finite implication alone.
