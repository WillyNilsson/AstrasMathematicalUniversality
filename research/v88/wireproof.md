# V88 · The cost of reaching a common centre

[Statement](wire.md) · [Local prime application](wirelift.md) · [Lean scope](wirechecks.md)

## 1 · A square of small crossings

Let $d$ satisfy the triangle inequality and $d(x,y)\le s|x-y|$ on the Euclidean plane for $s>0$. Only these two conditions will be used. For $r>0$ define
$$
 \ell_i(r,a)=2sr-d(a-re_i,a+re_i),\qquad
 L(r,a)=\ell_1(r,a)+\ell_2(r,a).
$$
Each loss is nonnegative, and increases weakly with radius at fixed centre. To see the latter, route a larger segment through both ends of a smaller one and use the linear bound on the two added pieces.

Fix $m\ge1$ and $0<mr<R$. Put $z_i=(2i+1-m)r$ for $0\le i<m$. For one horizontal row at height $z_j$ route $(-R,0)$ to $(R,0)$ through the $m$ contiguous segments of length $2r$ centred at $(z_i,z_j)$. Use the actual cost on each such segment. Use $s$ times Euclidean length on the two end connectors. With $b=R-mr>0$ this gives
$$
 \sum_i\ell_1(r,(z_i,z_j))
 \le \ell_1(R,0)+2s(\sqrt{b^2+z_j^2}-b)
 \le \ell_1(R,0)+s z_j^2/b.
$$
The last inequality follows by squaring or rationalizing the difference. Use vertical columns for the other axis. The sum of the $m$ squared offsets is $r^2m(m^2-1)/3$ by telescoping the differences of consecutive cubes at the segment endpoints. Hence
$$
 \boxed{\sum_{i,j} L(r,(z_i,z_j))\le
 m\left(L(R,0)+\frac{2s r^2(m^2-1)}{3(R-mr)}\right).}
\tag{72}
$$
In particular at least one of the $m^2$ centres has total loss bounded by the right side divided by $m^2$. Both directions are measured there for the **same** $d$.

## 2 · Passing from relative to absolute accuracy

Suppose $L(r,a)\ge E>0$ at every centre. For $0\le g<1$ put $m=\lfloor gR/r\rfloor$. With $m>0$ divide (72) by $m$ and use $mE\ge gRE/r-E$, $mr\le gR$ to obtain
$$
 L(R,0)\ge R\left(gE/r-\frac{2s g^2}{3(1-g)}\right)-E .
$$
For $m=0$ the right side is nonpositive. Take $g=1-1/u$ where $u=\sqrt{1+3E/(2sr)}$. The expression in parentheses becomes $G_s(E/r)$ in [(71)](wire.md). The difference from the value at any other $0\le g<1$ is $2s(u(1-g)-1)^2/(3(1-g))$.

In particular, suppose for each $0<y<x$ there are arbitrarily small $r>0$ at which $L(r,a)\ge yr$ for **all** $a$. Apply (71) at each such $r$, let $r$ decrease to zero, then let $y$ increase to $x$. We obtain
$$
 L(R,0)\ge R\,G_s(x)
\tag{73}
$$
at every positive radius. This step incurs no rounding cost.

## 3 · One tuple

For a fixed $\mu\in C$ let $d(x,y)$ be the sum over $I$ of $\omega_v$ times the expected log price of the binary wire joining $x,y$, divided by $\log 2$. At coincident sites use zero. Composition by integral contractions gives the triangle inequality and dominance gives the required upper bound. Additivity gives $L(R,0)=L_I(\mu,R)$. A bound on the minimum at $r$ therefore applies at **every** centre in every tuple, by common translation. Equation (71) follows.

For each $r$ and finite $I$ the minimum is attained by compactness, since the wire functions are continuous coordinates and bounded. Condition (70) and (71) force this minimum to be zero. The closed zero sets for positive integer radii and finite $I$ have the finite intersection property. Take the union of the place sets and the largest radius, and use nonnegativity and monotonicity. A point in their intersection has at each place zero expected deficit on each of the countably many axis tests. At that place the law is carried by their common closed equality set. By [the crossing and residue argument](anchors.md) this is exactly the required normalization. This last application uses the integral shifted crossing inequality, AAC convexity once the metric is Euclidean, and the OpenAI mean-width theorem on the residue geometry. No simultaneous almost-sure assertion across an uncountable set of tests is needed.

Conversely every normalized tuple gives zero identically. Compactness is needed for the closed solution in $C$. Without it the same argument gives a point in the compact closure when the ambient hypotheses still hold.
