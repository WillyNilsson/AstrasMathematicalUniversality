# V88 · A divided quadratic with high degree after reduction

[Application to local prices](chargedgap.md) · [Lean proof and checks](chargedchecks.md)

**Degree theorem.** Fix any prime $p$, an integer $s\ge1$ and $P=p^s$. Use
$$
 r=1+2(P-1)/(p-1)
$$
pairs of digits $x_i,y_i\in\{0,\ldots,p-1\}$. In the following definition both the products and the sum are ordinary integers,
$$
 Q=\sum_{i=1}^r x_i y_i,\qquad
 S=\{(x,y):P\mid Q\},\qquad f=Q/P\bmod p\quad\text{on } S.
$$
The least total degree of a polynomial over $\mathbb F_p$ agreeing with $f$ on $S$ is **exactly $2P$**. Its values off $S$ can be arbitrary. The lower bound is proved in [CarryDepth](lean/V88/CarryDepth.lean). The upper bound and the use of this result for minors are hand arguments.

The comparison is with a **particular** weighted polynomial representation. Here the number of variables also grows with $P$. There is no exponential computational lower bound in the input length.

## 1 · What detects the carry?

Use the monomial weight $g=(x_r y_r)^{p-2}$, identically one for $p=2$. Then in $\mathbb F_p$,
$$
 \sum_{S} g\,u=0\quad(\deg u<2P),\qquad
 \sum_{S} g\,f\ne0 .
 \tag{1}
$$
For a function $w$ on the whole digit box use the polynomial
$$
 B_w(T)=\sum_{x,y} w(x,y)(1+T)^{Q+P-1}\in\mathbb F_p[T].
$$
By Lucas's binomial congruence, at index $Pt+P-1$ the coefficient of an individual power is zero unless $P\mid Q$, and then is $\binom{Q/P}{t}$ modulo $p$. Indeed the bottom $s$ digits in the index are all $p-1$, which forces the same bottom digits in $Q+P-1$. The upper digits then give the claimed coefficient. Thus the coefficients of $B_w$ at $P-1$ and $2P-1$ are respectively $\sum_S w$ and $\sum_S wf$.

## 2 · Vanishing and nonvanishing

For one pair consider
$$
 M_{a,b}(T)=\sum_{x,y}x^a y^b(1+T)^{xy}.
$$
Its order at zero is at least $\max(0,p-1-\min(a,b))$. Equality holds for $a=b\le p-1$. For a proof write $m_k(a,b)$ for the coefficient at $k$. The constant term is a product of power sums. Each sum vanishes at exponents below $p-1$ and is $-1$ at $p-1$, by summing on the field. The integer binomial identity
$$
 (k+1)m_{k+1}(a,b)=m_k(a+1,b+1)-k m_k(a,b)
$$
then gives both claims by induction, dividing only by integers from $1$ to $p-1$.

The polynomial $B_g$ is a product of these single-pair polynomials times $(1+T)^{P-1}$. Its exact order is
$$
 (r-1)(p-1)+1=2P-1 .
$$
This proves the second part of (1). Multiplying $g$ by a monomial $u=\prod x_i^{d_i} y_i^{e_i}$ lowers the guaranteed order by at most $\sum_i\min(d_i,e_i)\le\lfloor\deg u/2\rfloor$. For $\deg u<2P$ the resulting order is at least $P$. Thus the coefficient at $P-1$ is zero. Linearity proves the first part of (1), hence the lower bound on degree.

## 3 · Why the degree suffices

On $S$, the coefficient of $T^P$ in $(1+T)^Q$ is $Q/P\bmod p$. Expand the product over pairs. A term with indices $k_i$ summing to $P$ has factors $\binom{x_i y_i}{k_i}$. For $k_i<p$ this is a polynomial of total degree at most $2k_i$ since $k_i!$ is invertible. For $k_i\ge p$ use the polynomial representing that function of the two digits by interpolation, of degree at most $p-1$ in each variable and hence at most $2k_i$ in total. The entire coefficient has degree at most $2P$.

**Smallest illustration in this family.** At $p=P=2$ there are three pairs and 36 inputs in $S$. Exactly nine have $Q=2$. Thus the sum of $f$ is odd. The sum of every monomial of degree at most three vanishes on $S$ modulo two. For this last calculation one can just multiply the monomial by the indicator $1+Q$ and sum on all six bits. The product has degree at most five, so each monomial misses a bit and occurs an even number of times.
