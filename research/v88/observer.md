# V88 · When one observer has no spare dimensions

OBSERVER-088 and PROFILE-088. Hand results for review. We use [the original three sites and the source of four labels](links.md). No restriction on the density of the local maps. All necessities here survive algebraic degeneration in the indicated format.

**At a right angle, if either observer gets exactly the required input dimension, the cheapest bill in this model is the cost of sending both symbols separately.** This remains true however many slots are supplied to the center or to the other observer. Even the [one-helper improvement](relay.md) cannot be realized at that cost using these three links and a common label with one tight observer.

## 1 · A test at the other two sites

As before write $N=3^n,M=2^n,B=NM$, $n\ge1$. The source is
$$
 \sum_{h,a,d,z} e_{had}\otimes e_{haz}\otimes e_{hdz},\qquad
 (h,a,d,z)\in[g]\times[p]\times[q]\times[c].
$$
Set $K=gc$ and write the three dimension ratios above the necessary flattening ranks as
$$
 \lambda=\frac{gpq}{B},\qquad \mu=\frac{Kp}N,\qquad \nu=\frac{Kq}N.
$$
All three are at least one. These are ratios of dimensions, **before taking logs**. Our field is arbitrary. For limits we may extend to its algebraic closure.

Choose any $i$ of the $K$ pairs $(h,z)$. In the dual of the first observer's **output**, impose the vanishing of the tests on the input images for the other $K-i$ pairs. This costs at most $(K-i)p$ dimensions. Similarly at the second observer require vanishing on the $i$ selected pairs, costing at most $i q$ dimensions. Thus we get subspaces $U,V$ of dimensions at least
$$
 [N-(K-i)p]_+,\qquad [N-iq]_+
$$
such that testing the observers simultaneously on $U,V$ gives zero at the center. Every source summand is killed at one end. The condition persists in the Zariski closure. Indeed one can ask for subspaces of exactly the two lower dimensions. Their parameters are in projective Grassmannians and simultaneous vanishing is closed by the coordinate equations. The projection of this incidence set is closed. This standard projective argument also covers ordinary real and complex limits.

For the target each edge has a separate center coefficient, so any row hit by some test in $U$ is compatible with **no** column hit by some test in $V$. Let $S$ be the set of hit rows. Its size is at least $\dim U$. Its neighborhood $\partial S$ in the graph of ternary words differing in every coordinate has size at most $N-\dim V\le iq$. This is a true neighborhood, which can include members of $S$ if both parts are identified with ternary words.

We use two existing results of Joshua Brakensiek, [*Vertex Isoperimetry and Independent Set Stability for Tensor Powers of Cliques*](https://arxiv.org/abs/1702.04432), Theorems 1 and 10 in [the 2017 preprint](https://arxiv.org/pdf/1702.04432v1). Let $\Phi(x)$ be the infimum of neighborhood densities in all positive dimensions at row density at least $x$. We obtain the finite test
$$
 \boxed{\Phi\big([1-\mu(1-t)]_+\big)\le \nu t,\qquad
 t=0,\tfrac1K,\ldots,1.}\tag{1}
$$
The same test holds with $\mu,\nu$ interchanged. The published results concern the graph. The deductions about the three tensor inputs use the preceding subspaces.

## 2 · An exact minimum with one tight observer

By Brakensiek's Theorem 1,
$$
 \Phi(x)\ge x^\eta,\qquad \eta=\log_3(3/2),\qquad 1-\eta=\log_3 2 .
$$
For clarity, the power bound also follows by induction. Slice by one coordinate and order the three densities $a\ge b\ge c$. The three neighborhood slices have densities at least $b^\eta,a^\eta,a^\eta$. For $a>0$ the needed inequality reduces to $1+u^\eta/2\ge(1+2u)^\eta$ for $u=b/a\in[0,1]$, using $c\le b$ and $3^\eta=3/2$. Both endpoints give equality. The ratio of the two derivatives on the open interval is $\tfrac14((1+2u)/u)^{1-\eta}$, decreasing from infinity to $1/2$. The base case of one coordinate is immediate, as is $a=0$.

If $\mu=1$, take $i=1$ in (1). Then
$$
 \nu\ge K^{1-\eta}.
 \tag{2}
$$
In particular **both** observers can be tight only at $K=1$. The source then has $g=c=1$ and $p=q=N$.

To compute the price, use $a,b'$ for the two distances from the center and $d$ for the distance between observers. The width is $W=(a+b'+d)/2$ and $\alpha=(a+b'-d)/2$. For the first observer tight, $p=N/K$, $q=\nu N/K$. Substitution gives the total log bill for $n$ copies
$$
 \begin{aligned}
 W\log g+a\log p+b'\log q+d\log c
 &= (a+b')\log N + b'\log\nu-\alpha\log g-2\alpha\log c\\
 &\ge (a+b')\log N +
 [b'(1-\eta)-\alpha]\log g+[b'(1-\eta)-2\alpha]\log c .
 \end{aligned}
$$
Thus the independent links minimize the bill whenever $d\ge a+\eta b'$. At $a=b'=1$ this covers angles from about $86.3982$ degrees to $180$ degrees. At a right angle both coefficients are strictly positive. For example $1-\eta>3/5$ since $2^5>3^3$, while $2-\sqrt2<3/5$. The optimal total bill is exactly $2\log N$, attained by sending the two words separately and dropping forbidden pairs at the center. For the other tight observer interchange the radii.

One can also keep track of the center. Since $K^2=g\mu\nu (N/M)/\lambda$, at $\mu=1$ equation (2) implies
$$
 \lambda\,\nu^{(1+\eta)/(1-\eta)}\ge g(3/2)^n .
$$
With a subexponential center ratio, $\nu$ must therefore grow with exponential base at least $(3/2)^{(1-\eta)/(1+\eta)}=1.205454\ldots$. This uses the **exact** first-observer dimension. A ratio tending to one need not meet that hypothesis.

## 3 · The exact envelope of the neighborhood test

Use $i=\lceil K(1-(1-x)/\mu)\rceil$ in (1). For all $x\in[0,1]$ this gives
$$
 \frac{1-x}{\mu}+\frac{\Phi(x)}{\nu}\ \le\ 1+\frac1K .
 \tag{3}
$$
Brakensiek's Theorem 10 gives a particularly concrete test here. The graph of $\Phi$ is the union of its images under the two maps
$$
 T_0(x,y)=(x/3,2y/3),\qquad T_1(x,y)=((1+2x)/3,(2+y)/3).
$$
The endpoints are $(0,0)$ and $(1,1)$, and both formulas agree at the join. Iterating gives the whole graph. In detail the maps contract by at most $2/3$, every graph point can be followed backward, and the continuous function obtained by iterating the corresponding rule on continuous functions with fixed endpoints is the unique bounded solution. This also proves continuity directly.

In particular the fixed point of $T_0 T_1$ is $(1/7,4/7)$. Using it and the swapped inequality gives
$$
 \boxed{\quad\frac1\mu+\frac1\nu\le \frac75(1+1/K),\qquad
 \mu\nu\ge\left(\frac{10}{7(1+1/K)}\right)^2 .\quad}\tag{4}
$$
Indeed the two coefficients in (3) at that point before division by the ratios are $6/7,4/7$. If $\log\lambda=o(n)$ then $K^2\ge(3/2)^n/\lambda$, so $\liminf\mu\nu\ge100/49$. The product is over the two observers. The result does not force both individual ratios to be at least $10/7$.

**Why this point?** For positive $A,B'$ maximize $A(1-x)+B'y$ on the graph. Every point has an infinite address of zeros and ones. The first map in the address acts last on the remaining point. Interchanging $10$ with $01$ changes the objective by $2(A-B')/9$ independently of the tail. Reading an initial 0 multiplies $A$ by $1/3$ and $B'$ by $2/3$ for the remaining problem. Reading 1 multiplies them by $2/3,1/3$ respectively.

If $A\ge B'$, one can choose 0 first. Move the first zero left across any preceding ones. The ratio $A/B'$ at the start of each exchange is at least one, so this never hurts. An all-ones sequence is no better than an initial zero followed by all ones. If $B'\ge A$, one can similarly choose 1 first. Repeating the rule attains the maximum by contraction. At equal weights alternating $01$ is optimal, proving that the maximum of $1-x+\Phi(x)$ is $10/7$.

More generally if $A\ge B'$ choose $j\ge0$ so $1\le 2^{-j}A/B'\le2$. The address $0^j(01)^\infty$ works. Its coefficients $(1-x,y)$ are
$$
 \left(1-\frac{3^{-j}}7,\ \frac47(2/3)^j\right).
$$
For the reverse ratio swap the coefficients by symmetry of the two maps under $(x,y)\mapsto(1-y,1-x)$. This evaluates the left supremum in (3) with $A=1/\mu$, $B'=1/\nu$.

For $K\to\infty$ and ratios converging to finite positive values the limiting test (1) is equivalent to requiring that supremum at most one. Necessity follows from (3). For sufficiency in the continuous test set $x=1-\mu(1-t)$ when positive, with the other case automatic. Thus $10/7$ per observer is sharp **for this symmetric limiting test**. It is not a construction of local maps. Even a factor of $100/49$ in dimension is a constant and vanishes in a log rate per copy.

## 4 · Next test

[The center test](slabs.md) gives another restriction in terms of $\lambda,\mu,\nu$. When the center ratio tends to one and $K$ grows, its bound on $\mu\nu$ is stronger. In contrast, (1) can use a tight observer even when the center has many extra dimensions. In both tests the chosen subsets of inputs satisfy their constraints one at a time. An actual map must satisfy them with **the same matrices**. That is a possible source of a stronger obstruction.
