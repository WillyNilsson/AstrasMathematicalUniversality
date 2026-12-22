# V87 · How often can neighboring copies be joined reversibly?

SEAM-087. Hand proof and [integer checks](../../diagnostics/seam87.py). This addresses one way of trying to remove the extra copy in [the main comparison, §4](finite.md). The **tensor price without that copy remains open**. Arbitrary linear maps, operations on a whole chain and other ways of comparing prices can do more than the local tables studied below.

**Answer for the six pairs.** Write two strings of colors, with different colors at each position. To join neighboring records, each of two observers must write one string of a new such record, seeing only part of the inputs. The result should let us recover either input given the other. Even allowing failures and coding many positions together, the best fraction of successes on independent uniform inputs is at most
$$
0.86172477^n
$$
for strings of length $n$. The exponential base is sharp to within $2\times 10^{-8}$. This fraction concerns a rule for joining the copies. It is **not** a bound on the difference of the two prices.

## 1 · What is local?

Let $G$ be a finite group of order $r$, let $\varnothing\ne D\subseteq G$ have size $m$, and put
$$
E=\{(x,y):x^{-1}y\in D\}.
$$
Each side has $r$ symbols and each symbol has $m$ neighbors. Use the same rule position by position on $E^n$, with $R=r^n$ symbols and $M=m^n$ neighbors on each side. The three colors are $G=\mathbb Z/3$ and $D=\{1,2\}$ in additive notation.

Take independent uniform inputs $a=(x,y)$ and $b=(u,v)$ in $E^n$. Allow two unrestricted functions
$$
P=p(x,b),\qquad Q=q(a,v)
$$
with values in $G^n$. A subset of the input pairs can be declared successful if the following hold.

* On this subset $(P,Q)\in E^n$.
* For every fixed $a$, successful outputs are distinct as $b$ varies. For every fixed $b$, successful outputs are distinct as $a$ varies.

No condition is imposed on the other outputs. Denote the best possible successful fraction by $\rho_n$.

**Why these inputs?** In [the segment argument, §2](latin.md), place the first report at $X$, the second at $Y$ and put $d=X-Y$. Suppose $X,Y$ are linearly independent. At two adjacent steps use labels $a,b$, copied at displacements $(-d,0)$ and $(0,d)$ respectively. Their complete labels meet at $0$. The observer at $X$ sees $x$ and both $u,v$. The observer at $Y$ sees both $x,y$ and also $v$. In a longer chain the adjacent exterior labels can be fixed first. They leave the same two argument lists at these sites. A reversible local difference as in that proof would succeed everywhere. Here the two observers are even allowed to use the extra symbols that the overlap makes available. This is a question about **one join**. No assertion about independence of successive successes is needed.

## 2 · An exact finite answer

Write $e(S,T)$ for the number of edges from $S$ to $T$ in $E^n$, where $S,T\subseteq G^n$. Then
$$
\boxed{M^2\rho_n=\max_{|S|=|T|=M}e(S,T).} \tag{1}
$$

**Construction.** Fix the two lists. For each $v$ biject its possible $u$'s with $S$ by $s_v$. For each $x$ biject its possible $y$'s with $T$ by $t_x$. Use
$$
P=xv\,s_v(u),\qquad Q=xv\,t_x(y).
$$
A common left translation preserves the difference. At fixed $x,v$ there are precisely $e(S,T)$ valid output pairs among $M^2$ choices. Given $a$, recover $v$ from $Q$ and then $u$ from $P$. Given $b$, recover $x$ from $P$ and then $y$ from $Q$. This also works for a noncommutative group.

**Upper bound.** Fix $x,v$. Vary $y$ along rows and $u$ along columns. Each column has a proposed first output and each row a proposed second output. If these occur with multiplicities $l_i,k_j$, the block with proposed output $(i,j)$ has at most $\min(l_i,k_j)$ successes, and none unless $(i,j)$ is valid. Write
$$
S_t=\{i:l_i\ge t\},\quad T_t=\{j:k_j\ge t\}.
$$
The success count is at most $\sum_t e(S_t,T_t)$ with $\sum_t |S_t|=\sum_t |T_t|=M$.

**Combining the lists.** Take any two pairs of lists of sizes $(a,b),(c,d)$ with $a+c,b+d\le M$. Keep the first pair and give both lists of the second pair the same uniform random left translation. Take the unions on each side. Before removing repeats, the expected number of cross edges between the two pairs is $M(ad+bc)/R$. Each repeated left symbol can cost at most $b+d$ edges, and each repeated right symbol at most $a+c$. The expected numbers of repeats are $ac/R,bd/R$. Thus the expected change from the sum of the two original counts is at least
$$
\frac{M(ad+bc)-(b+d)ac-(a+c)bd}{R}\ge0 .
$$
Indeed, put $A=a+c$, $B=b+d$, $s=a/A$, $t=b/B$. After division of the numerator by $AB$ we get
$$
M(s-t)^2+(M-A)s(1-s)+(M-B)t(1-t).
$$
If either total vanishes, there is nothing to prove. Choose a translation doing at least as well as the expectation and fill to the specified totals using unused symbols. Repeat to combine all the levels into one. This proves (1).

In particular, if a protocol can choose among $L$ pairs of local tables with the choice supplied to both observers and the decoder, its success is at most $L\rho_n$ by a union bound, provided the injectivity conditions hold within each choice. If each output may have up to $K$ successful preimages per row and per column instead, the block argument gives the further factor $K$.

## 3 · The exact rate is an entropy maximum

Use natural logarithms and write $B=\log m$. For random variables $(I,J)$ supported on $E$ and a finite selector $W$, put
$$
F=\max\{H(I,J\mid W):H(I\mid W)\le B,\ H(J\mid W)\le B\}.
$$
The maximum exists. The three conditional entropies range over the convex hull of a compact set of triples from laws on $E$. By Carathéodory at most four values of $W$ suffice. Then
$$
\boxed{\rho=\lim_{n\to\infty}\rho_n^{1/n}=\exp(F-2B),\qquad
\exp(-O(\log(n+1)))\,\rho^n\le\rho_n\le\rho^n.} \tag{2}
$$
The implicit constant can depend on the fixed graph.

**Converse.** Draw a uniform edge between two lists attaining (1). Its joint entropy is $\log e(S,T)$. Choose a uniform independent position. Let $W$ give its index and **both** prefixes before it. The joint entropy at that position conditional on $W$ is $\log e(S,T)/n$ by the chain rule. Each marginal conditional entropy is at most $\log M/n$ by dropping the other prefix and using the size of its list. This proves the upper bound.

**Attainment in the limit.** Take a maximizing law and allocate $\lfloor n\Pr(W=w,I=i,J=j)\rfloor$ occurrences of edge $(i,j)$ in block $w$. Use one fixed edge for all unused positions. For counts $b_i$ of total $b$, the log multinomial coefficient is
$$
L(b_i)+O(\log(n+1)),\quad L(b_i)=b\log b-\sum_i b_i\log b_i ,
$$
for a fixed alphabet, with $0\log0=0$. The coefficient is at most $\exp L$ by the multinomial theorem. The function $L$ is nondecreasing in every count, by its partial derivative $\log(b/b_i)$ and continuity. Thus the product of the marginal type classes on either side has size at most $M$, even after rounding. Rounding costs $O(\log(n+1))$ in joint $L$, since each count changes by less than one and the number of counts is fixed. Each concatenation of the joint type classes is an edge between the two lists. There are at least $\exp(nF-O(\log(n+1)))$ of these. Fill both lists to size $M$ and apply (1).

**Perfect or exponentially small.** We have $\rho=1$ exactly when $D$ is a coset of a subgroup. Indeed $H(I,J\mid W)\le H(I\mid W)+H(J\mid W)\le2B$. Equality requires conditional independence. For every active $w$ the two conditional supports form a complete rectangle, so each side has size at most $m$ by regularity. Their entropies must both equal $B$ for every such $w$. Hence we need a complete $m$ by $m$ rectangle, which also suffices by (1) and taking powers.

If $S,T$ give such a rectangle then $xD=T$ for all $x\in S$. With $x_0\in S$ the subgroup $H=\{z:zD=D\}$ contains $x_0^{-1}S$ and has size at most $m$, since $H\delta\subseteq D$ for any $\delta\in D$. So $D=H\delta$. Conversely this coset gives the rectangle $H\times H\delta$. In this case the whole graph is a disjoint union of such rectangles, indexed by the left cosets of $H$. A label can be written as (component, row, column). Give each of the three alphabets a cyclic addition. The component and row give the first symbol, the component and column the second. This meets the hypotheses of [the reversible operation theorem](latin.md). That theorem then does give equality of the original and corrected prices under its assumptions. The converse about **prices** does not follow.

## 4 · Why the same rate has a tensor norm formula

Let $A$ be the zero-one matrix of $E$. Define for $s,t\ge0$
$$
K(s,t)=\max_{\lambda,\mu}\sum_{(i,j)\in E}\lambda_i^s\mu_j^t
$$
over probability vectors, using $x^0=1$ also at zero. For $s,t\in[0,1]$ this is the induced $\ell_{1/t}\to\ell_{1/(1-s)}$ norm of $A$, using the usual endpoint conventions. Nonnegative vectors suffice. Then
$$
\boxed{\rho=\min_{\substack{0\le s,t\le1\\s+t\ge1}}
       m^{s+t-2}K(s,t).} \tag{3}
$$

To see this, the Gibbs variational formula gives
$$
\log K(s,t)=\max_{P\text{ on }E}
  \{H_P(I,J)-s H_P(I)-t H_P(J)\}.
$$
For fixed $P$ choose $\lambda,\mu$ equal to its marginals. The cross-entropy inequality proves optimality. Zero entries can equally be handled by limits. The same maximum holds on the convex hull of the entropy triples. The two budget constraints in §3 therefore give
$$
F=\inf_{s,t\ge0}[(s+t)B+\log K(s,t)] .
$$
For $m>1$ this is ordinary supporting hyperplane separation. Separate the compact hull from the open region $x<B,\ y<B,\ z>F$. The separating functional pointing toward that region has coefficients $(-s,-t,c)$ with all three parameters nonnegative. It has $c>0$ since the hull contains $(0,0,0)$ and $B>0$. Divide by $c$ to get the upper bound $F$ for the dual at this pair of multipliers. Testing any feasible point gives the reverse inequality. For $m=1$ the graph is a matching and $s=t=1/2$ gives $K=1$.

If $s>1$, the maximum in $\log K$ is $(1-t)_+B$ even at $s=1$. Indeed the expression is
$$
(1-s)H(I)+(1-t)H(J\mid I)-t\,\mathrm I(I;J),
$$
where $\mathrm I$ denotes mutual information. Fix $I$ and choose $J$ uniform on its neighbors or deterministic as appropriate. Thus we can reduce $s$ to one, and similarly for $t$. If $s+t<1$, use
$$
(1-s-t)H(I,J)+s H(J\mid I)+t H(I\mid J).
$$
All three entropy maxima occur together on the uniform edge. The dual value there is nonincreasing as $s+t$ rises to one, since $m\le r$. This proves (3). For the six pairs, symmetry and convexity of $\log K$ allow $s=t=\theta$. No tensor norm multiplicativity assumption enters (1)–(3).

## 5 · The six ordered pairs

### A short strict bound

Take $\theta=2/3$. For the three-by-three matrix with ones off the diagonal,
$$
\|A\|_{3/2\to3}=(8/3)^{1/3}.
$$
Write the input as $u_i=z_i^2$ with $z_i\ge0$. For any two of these roots,
$$
x^4y^2+y^4x^2
=2x^3y^3+x^2y^2(x-y)^2
\le 2x^3y^3+(x^3-y^3)^2/9
$$
since $x^2+xy+y^2\ge3xy$. With $U=\sum_i z_i^6$ and $V=\sum_{i<j}z_i^3z_j^3$, expanding the cubes gives
$$
\sum_{i<j}(u_i+u_j)^3\le 2U+6V+(2U-2V)/3
=\tfrac83(U+2V).
$$
Equal inputs give equality. Thus $\rho_n\le (2/3)^{n/3}$ already without any computation.

### A tighter interval by integer inequalities

The [reproduction script](../../diagnostics/seam87.py) checks
$$
\boxed{0.86172475<\rho<0.86172477.} \tag{4}
$$
This interval is a computer-assisted bound for the real optimization in (2)–(3). It is separate from the Lean build.

* **Lower.** Use a single joint law proportional to
$$
\begin{pmatrix}0&b&a\\ c&0&b\\ d&c&0\end{pmatrix},\qquad
(a,b,c,d)=(17757,8598,890,190).
$$
The sum is $N=36923$. The marginal counts are $a+b,b+c,c+d$ up to reversal. With $L=0.86172475$ the two exact comparisons are
$$
N^N<2^N\prod_{\text{one marginal}} k^k,\qquad
N^N>(4L)^N\prod_{\text{six entries}} k^k.
$$
After taking logs they give both marginal budgets and the desired strict lower bound on $e^{H(I,J)}/4$.
* **Upper.** In (3) take $\theta=71/100$ and $q=1/(1-\theta)=100/29$. Optimizing one probability vector by Hölder reduces the test for $U_*=0.86172477$ to
$$
\sum_{i<j}(r_i^\theta+r_j^\theta)^q<4U_*^q\quad
\text{for every probability vector }r .
$$
By symmetry start from the triangle with corners $(1,0,0),(1/2,1/2,0),(1/3,1/3,1/3)$. On a triangle with barycenter $g$, replace each concave power by its upper tangent
$$
g_i^\theta(1-\theta+\theta r_i/g_i).
$$
The sum of powers of these nonnegative affine expressions is convex, hence bounded by its largest vertex value. If this test fails subdivide at the three edge midpoints and try all four children. No part of the boundary is omitted.
* **Arithmetic.** All tangent evaluations and outer powers on the left are rounded **up** to multiples of $10^{-11}$. For a rational power the rounding is checked by clearing denominators and comparing integer powers. A floating point estimate merely initializes the search. On the right use the strict lower approximation $(\lceil10^{11}U_*^q\rceil-1)/10^{11}$ before multiplying by four. The test visits 3,085 triangles, reaching depth 13.

### Small lengths

| Length | Best successes per fixed $x,v$ | One-letter strategy repeated |
|---:|---:|---:|
| 1 | 3 of 4 | 3 |
| 2 | 10 of 16 | 9 |
| 3 | 35 of 64 | 27 |
| 4 | 116 of 256 | 81 |

The script uses (1). In each coordinate replace the first set by initial intervals in each fibre and the second by final intervals. For a fixed pair of fibres with all other coordinates unequal, the edge count is the product of their sizes minus their intersection size, so it cannot decrease. Later compression preserves earlier monotonicity because nested slices have ordered sizes. It suffices to enumerate first sets closed downwards in the coordinate order and take the $M$ largest column scores. For $n\le3$ we also searched without compression, placing one member at zero by translation. The two computations agree for **every** pair of budgets up to $M$. The script tests the actual construction and the two injectivity requirements on all its input pairs up to length four. It also checks all nonempty difference sets of the permutation group on three objects.

## 6 · Consequence for the comparison

Grouping letters helps already at length two. Nevertheless, even with separate local tables for each block length, full coverage would require **exponentially many** choices of table if those choices are the only extra help. Equation (3) identifies a precise norm obstruction to a reversible copying argument. To settle [the price question](finite.md) one must still control transformations outside this model, or find a different way of proving the equality. In particular a failed local construction cannot serve as a strict inequality for a geometric tensor functional.
