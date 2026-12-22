# V88 · Testing a rational geometry on binary labels around one square

**Status.** Hand theorem for review conditional on [binary extraction][binary]. The two-dimensional arrangement and the spacing argument below adapt [Rodgers's translated cube and signed recovery][signed]. This is a reduction of the open arithmetic question, without an answer to whether all geometric functionals pass the test. The square is its **whole perimeter** with growing numbers of sites. It is not the four wire endpoints in the square lemma.

## 1 · One test at each size

Fix a homogeneous rational flat $F$ with the hypotheses of [extraction §2](extraction.md). Work in a fixed orientation of the plane. On the boundary of $[0,1]^2$ place $m$ equally spaced sites on each side, one endpoint included, the other excluded, going around once. Each of these $N=4m$ sites has alphabet $\{0,1\}$. Write $F_N$ for the log value on this one format. Its width is exactly 2.

Let $E_F(N)$ be the largest **total** loss $F_N(X)-F_N(B)$ over $X,B\in\mathbb Z^{\{0,1\}^N}$ satisfying
$$
 \boxed{\quad 0<\|X\|_1\le 2^{N-1},\qquad
 \|B\|_\infty\le 2^{N^2},\qquad
 X\equiv B\pmod{2^N}.\quad}
\tag{1}
$$
This is a finite test. $B=0$ is impossible, $B=X$ is allowed, and the coordinate expansion gives $0\le E_F(N)\le2N\log 2$. Even with these caps the search is enormous and the values need not be computable.

**Dichotomy.** Exactly one alternative holds.

* $F$ satisfies the [Rodgers fixed-prime inequality][r2] at 2 on **every** placement and alphabet. Then for all $N=4m\ge4$
  $$
     E_F(N)\le 2\log\frac{3}{2^{1/N}-1}
       \le 2\log\frac{3N}{\log 2}.
  \tag{2}
  $$
* There are $\varepsilon>0$ and $N_0$ such that **for every** $N=4m\ge N_0$ one has $E_F(N)\ge\varepsilon N$.

In particular the fixed-prime statement for this $F$ is equivalent to
$$
 \liminf_{m\to\infty}\frac{E_F(4m)}{4m}=0 .
\tag{3}
$$
With [the comparison dependencies](comparison.md) the same test characterizes the arithmetic input to both constructions. In the first alternative $\|X\|_2\le\|X\|_1\le 2^{N-1}$ gives $\delta\ge1/N$. Use $R=\exp(F_N/2)$ and $e^a\ge1+a$ for (2). The rest proves the contrapositive with a uniform gap, including an optional variant where the sizes are bounded entry by entry.

## 2 · Start with a single failure

Suppose there is a positive-width placement and a congruence $T\equiv Y\bmod 2^j$ with nonzero integral tensors and
$$
 a=\log_2\|T\|_2<j,\qquad
 2^{1-a/j}>1+3u,\qquad u=\exp((F(Y)-F(T))/w).
\tag{4}
$$
Here $w$ is the width of the placement. All logarithms with subscript 2 count bits. Other logarithms are natural. Select $0<t<1-a/j$ with $1+2u<2^t$. These inequalities are strict. By continuity under movement of each finite leg, approximate the positions by rational points preserving strictness. Dilate to integer points $v_i\in[-A,A]^2$ with $A\ge1$ integral. Homogeneity leaves $u$ unchanged by dilation. Recompute $u,w$ at the chosen positions, keep the same $t$, and put
$$
 f=F(T),\qquad \gamma=w\log\frac{2^t}{1+2u}>0,\qquad
 b=j(1-t)>a,\qquad \alpha=(a+b)/2>0 .
\tag{5}
$$
Locations can repeat. Write $d_i$ for the finite alphabet sizes and $L=\sum_i\lceil\log_2 d_i\rceil$. A failure implies $L\ge1$ since scalars are free. The constants in what follows may depend on this one failure.

## 3 · Use a square of translates

Take $T_0>2A$ an integer, temporarily fixed. Use $M=T_0^2$ copies translated by every point $x\in\{0,\ldots,T_0-1\}^2$. The leg $i$ at $x$ is at $x+v_i$. At each core node
$$
 z\in\{A,\ldots,T_0-1-A\}^2
$$
group all legs $i$ from $x=z-v_i$ into one internal index. There are $M_0=(T_0-2A)^2$ such nodes. The exterior consists of exactly $M-M_0\le4AT_0$ copies of **each** leg. It is nonempty. Its width $w_\partial$ is positive. For example, all translates with first coordinate zero have an exterior leg with least first offset, so varying the second coordinate gives two distinct points.

For [binary extraction][binary] repeat each internal index at arbitrary nonempty lists of positions. Project to one occurrence at a point $z'$ per core node and separate the local factors. After undoing each original translation the mean displacement is
$$
 M^{-1}\sum_{z\ {\rm core}}(z'-z)
$$
for **every** leg $i$, since each such leg visited each core node once. Joint convexity, translation invariance and exact products give the required lower bound $Mf$ on every repetition. This is the reason full two-dimensional translates can replace the one coordinate per leg of the translated cube. There is no assumption of invariance under changing the orientation.

As in [extraction §3](extraction.md), apply binary extraction with loss $M\gamma/16$, repeat by multiples and perform signed recovery on the retained rows. For every sufficiently large positive multiple $\nu$ of a fixed $\nu_0(T_0)$ we obtain one signed contraction $U$ on exterior words of length $\nu$, with $D=\nu M$ and
$$
 F(U)\ge D(f-\gamma/8),\qquad
 \log_2\|U\|_\infty\le aD+M_0/2 .
\tag{6}
$$
Indeed at fixed $T_0$ the additional recovery loss $w_\partial M_0\log(O(\nu+1))$ is $o(D)$. The simultaneous square-sum bound already bounds each individual entry. The chosen contraction uses only $0,\pm1$. Large recovery coefficients are absent from this array.

For this same contraction replace the input by the retained expansion of [retention §2](retention.md) with $D$ factors, keeping more than $tD$ letters $Y$. Denote the output by $V$. Then
$$
 U\equiv V\bmod 2^{j\lceil(1-t)D\rceil},\qquad
 F(V)\le D(f-7\gamma/8),\qquad
 \|V\|_\infty\le (\|T\|_1+2\|Y\|_1)^D .
\tag{7}
$$
For the middle bound apply [extraction §4](extraction.md) with $z_p=2$, using counts at each of the $M$ translates. The loss is at most $w_\partial M\log(\nu+1)=o(D)$ at fixed $T_0$. The norm bound follows by summing absolute values over all ordered words before collecting, since $\|T-Y\|_1+\|Y\|_1\le\|T\|_1+2\|Y\|_1$ and the contraction entries have modulus at most one. For large $\nu$ the bound (6) is strictly below $bD$ in bits, so $V\ne0$ by congruence.

## 4 · Put every exterior bit on a regular perimeter

At its present position inject each exterior leg word into $\nu\lceil\log_2 d_i\rceil$ binary digits, using zeros on the unused tuples. There is an integral coordinate projection inverse on these arrays. The grouping and restriction rules therefore preserve values. Trivial alphabets cost no digits. Let
$$
 P_0=2A(A+1)L .
$$
Each side of $[0,T_0]^2$ has $T_0$ unit bins. Assign each exterior bit to one bin by the following rule.

1. For a position $(r,s)$ take the west side if $r<A$, east if $r\ge T_0-A$. Otherwise take south if $s<A$, north otherwise. These are all the cases outside the core.
2. On the chosen side use the bin whose **lower coordinate** is the tangential coordinate clamped to $[0,T_0-1]$. The bin includes one endpoint and excludes the other according to the cyclic orientation.

For any one $i$, positions are distinct lattice points in $[-A,T_0-1+A]^2$. At most $2A$ normal coordinates and $A+1$ tangential coordinates can contribute to one bin. Its load is at most $\nu P_0$ digits. Moving a bit to any point of that bin costs at most $(2A+2)\log 2$ in either direction by the wire bound. The total price change **per tensor** is at most
$$
 (2A+2)\log 2\cdot\nu L(M-M_0)\le C_0\nu T_0,\qquad
 C_0=4A(2A+2)L\log 2.
\tag{8}
$$

With $m$ sites per side every half-open unit bin has at least $\lfloor m/T_0\rfloor$ of the sites, on either orientation. If this is at least $\nu P_0$, inject the bits into distinct sites in each bin. Fill unused sites with a fixed basis vector. Move to those points and dilate by $1/T_0$ to the unit square. All digit operations and padding preserve the two coefficient bounds and the congruence, and use the same maps on both tensors. Let $X,B$ be the resulting arrays. By (6)–(8), once $T_0$ is sufficiently large, $2C_0/T_0\le\gamma/4$ and
$$
 F_N(X)-F_N(B)\ge \frac{\gamma D}{2T_0}.
\tag{9}
$$

## 5 · Match the prescribed precision and site count

The important freedom is that **padding with a fixed basis vector does not change the absolute sum**. The charge for bounding the absolute sum is paid before any padding. Write $d=\prod_i d_i$. There are at most $d^{\nu(M-M_0)}$ original exterior coordinates, so (6) gives
$$
 \log_2\|X\|_1\le D\left(a+\frac{4A\log_2 d}{T_0}\right)+M_0/2.
\tag{10}
$$
Choose one $T_0$ so large that all of the following hold:
$$
 T_0>2A,\qquad 2C_0/T_0\le\gamma/4,\qquad
 \alpha T_0/4>P_0+1,\qquad
 a+\frac{4A\log_2 d}{T_0}<\alpha .
$$
This is possible since $\alpha>a$. Now fix the extraction power $\nu_0$ for this square of translates. For **each** sufficiently large tested size $N=4m$ choose
$$
 \nu=\nu_0\left\lfloor \frac{N}{\alpha\nu_0 T_0^2}\right\rfloor,\qquad D=\nu T_0^2 .
$$
As $m\to\infty$ we have $\nu\to\infty$ through multiples,
$$
 D\le N/\alpha,\qquad
 N/D\to\alpha,\qquad
 \frac{m}{\nu T_0}\to\frac{\alpha T_0}{4}.
$$
Thus the bins have capacity for all sufficiently large $m$. The depth $bD$ exceeds $N$ eventually. The strict margin in (10) gives $\log_2\|X\|_1\le N-1$ eventually. With $h=\log_2(\|T\|_1+2\|Y\|_1)$ the other size bound follows from $hD\le hN/\alpha\le N^2$ eventually. Consequently (9) is a lower bound for $E_F(N)$. Its right side divided by $N$ tends to $\gamma/(2\alpha T_0)>0$. For instance $\varepsilon=\gamma/(4\alpha T_0)$ works.

Only one extraction power $\nu_0$ is needed for the entire tail of sizes. It may be arbitrarily large, so the proof does not give a feasible first test size. The cap $2^{N^2}$ can be replaced by $2^{N g(N)}$ for **any** prescribed $g(N)\to\infty$ with $g(N)\ge1$. The constructed arrays in the second alternative even have $\log_2\|B\|_\infty=O_F(N)$ once a failure for $F$ is fixed.

## 6 · Variant with entrywise caps only

For $k\ge1$ let $E'_F(k,N)$ be the maximum total loss on the same perimeter subject instead to
$$
 0<\|X\|_\infty\le 2^{(k-1)N},\qquad
 \|B\|_\infty\le 2^{k^2 N},\qquad
 X\equiv B\pmod{2^{kN}} .
\tag{11}
$$
In the first alternative $E'_F(k,N)\le 2\log(3/(2^{1/(2k)}-1))$ independently of $N$ by $\|X\|_2\le 2^{N/2}\|X\|_\infty$. In the second there is a uniform $\varepsilon'>0$ such that **for every sufficiently large** $k$ and **every sufficiently large** $N=4m$ depending on $k$ we have $E'_F(k,N)\ge\varepsilon'N$.

Indeed choose a positive integer $C$ with $\alpha C/4>P_0+1$, take $T_0=Ck$ and replace $N$ by $kN$ in the numerator defining $\nu$ in §5. With $k$ fixed and $m$ increasing, now $kN/D\to\alpha$ and $m/(\nu T_0)\to\alpha C/4$. Thus $bD>kN$ eventually. By (6), $\log_2\|X\|_\infty\le aD+M_0/2\le(k-1)N$ eventually since $k(1-a/\alpha)>1$ for large $k$. Also $hD\le hkN/\alpha\le k^2N$ for $k\ge h/\alpha$. The right side of (9) divided by $N$ tends to $\gamma/(2\alpha C)>0$, independently of $k$. In this variant no uniform bound on the starting $N$ as a function of $k$ follows, because $\nu_0$ can depend on $T_0$.

## 7 · What the reduction leaves open

A single failure anywhere forces loss proportional to the number of binary legs, using a fixed set of coefficient constraints and just one placement at each size. On a good flat (2) bounds the **total** loss logarithmically in $N$. The result gives a concrete test for failure at scale. We lack a proof of sublinear loss on any unbounded sequence of these perimeters for a general homogeneous flat.

A fixed number of small-format checks cannot establish the positive alternative. Projecting the perimeter to only four corners would cost order $\nu T_0^2$ before scaling, which can exhaust the gap in (7). No four-point reduction is claimed.

[binary]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/measured-subspaces/section-5-8.md
[signed]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-6.md
[r2]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-2.md
