# V88 · Attaching independent character tests to one symbol

[Statement](twoletters.md) · [Directional reduction](anglesplit.md)

We give the finite argument explicitly. The tools are the interval proof of mixing in [OpenAI, *Simultaneous adelic comparison and arithmetic tensor geometry* (SAC), Lemma 3.4][sac], its probe comparison in [§4.4][mix] and the extrusion argument in [ATG Lemma B.4][atg]. SAC goes on to work with contexts in sectors. Here a whole-plane quantity is evaluated first and the sectors will be obtained by ordinary polygonal limits.

## 1 · Lists and the cost of a new item

Fix the perfect pairing of [twoletters §3](twoletters.md), and put $k=\log q$. A list $\mathcal A$ contains a nonempty collection of direct readings $X$ of one uniform symbol $x\in G$. It can also contain items $Y_j$, each a nonempty finite set. Such an item introduces a fresh $y_j\in H$ shared at $Y_j$ and multiplies the coefficient by $B(x,y_j)$. Use
$$
 \Phi(\mathcal A)=
 P\left(\sum_{x,(y_j)}[x]_X\prod_j B(x,y_j)[y_j]_{Y_j}\right)
       -k\sum_j W(Y_j).
\tag{1}
$$
This normalization subtracts the value of every independent $y_j$ before its interaction. For one item write
$$
 R(X,Y)=P(T_B(X,Y))-kW(X)-kW(Y).
$$
All the arrays are nonzero since the readings distinguish the assignments. A direct reading can be dropped by an all-ones covector when another remains. A direct reading at a known point can be duplicated for free. If a copy of $x$ is already present at any point in $Y$, attaching $Y$ has zero net cost. A local diagonal unit there inserts or removes the phase from the independent label.

**Repeated items.** In the presence of the item $Y$, adding a further item $Y'\supseteq Y$ is free after the subtraction in (1). Indeed $B(x,y)B(x,y')=B(x,y+y')$. At each point of $Y$ use $y'\!$ to replace $y$ by $y+y'$ reversibly, leaving the independent $y'$ on $Y'$. This also proves idempotence of an entire list.

Convexity in a moving leg implies a direct reading at any point on a segment between two available readings is free. The increment is nonnegative, convex, and zero at both endpoints. For an item $Y$ translated as a block the subtracted seed width is constant. Its net increment is **always nonnegative**. To see this, arrange for a direct reading of $x$ at one point $a$ and give it an extra copy at $a+\epsilon v$, where $v=b-a$ and $b\in Y$. Translate all the old data by $tv$ while keeping the new item fixed. The cost before the attachment is constant. On $1-\epsilon\le t\le1$ there is a free reading at $b$, so the convex net increment vanishes on an interval and is nonnegative everywhere. Evaluate at $t=0$ and let $\epsilon\downarrow0$, using movement continuity. If $v=0$ the assertion was already known. Hence convex hulls work for copies of a translated item too. If the translations $v_i$ are present, adjoining the item translated by any $v\in\operatorname{conv}\{v_i\}$ costs zero by convexity and idempotence.

## 2 · Diminishing returns

For either kind of new item $J$ (direct reading or character test), put $D(J\mid\mathcal A)=\Phi(\mathcal A\cup\{J\})-\Phi(\mathcal A)$. For $\mathcal B\subseteq\mathcal A$ with a direct reading in $\mathcal B$,
$$
 0\le D(J\mid\mathcal A)\le D(J\mid\mathcal B).
\tag{2}
$$
Take independent symbols $x,x'$ with the lists $\mathcal A(x),\mathcal B(x')$. In their product, adding $J(x+x')$ costs at least adding $J(x)$. Indeed take a reading at $a$ of $x'$ and use the extra nearby copy and interval argument of §1, translating **only** $\mathcal B$. At $b$ in the new item the two attachments are interchangeable when $x'$ is available there. For a direct reading this is a controlled translation, and for a character test it multiplies by $B(x',y)$ or its inverse at $b$. With $J(x)$ the value is constant as $\mathcal B$ moves, by product additivity and translation invariance. The mixed value is convex and agrees on the interval. This proves the claimed lower bound by continuity.

Now change the second variable to $z=x+x'$. The matched direct readings in $\mathcal B(z-x)$ become readings of $z$ using $x$ in $\mathcal A$. For each matched pair of seeds $b,c$ the coefficient changes by
$$
 B(x,b)B(z-x,c)=B(x,b-c)B(z,c).
$$
Permute the first seed to $b-c$ at each matched position. The whole output is thus locally equivalent to the product with the new item attached to $\mathcal B(z)$ alone. Seed costs are the same. This proves (2). The rule holds for a block of new items by adjoining them in the same order on both sides.

Two consequences will be used. An item can be replaced **for an upper bound** by a direct reading at any one of its points. Also the loss in an increment caused by supplying another item is no larger than the corresponding loss for stronger items. In detail let
$$
 I(J;K\mid\mathcal A)=D(J\mid\mathcal A)-D(J\mid\mathcal A\cup K),
$$
using a block for $J$ or $K$ when convenient. This is symmetric by expansion. If $J'$ supplies $J$ for free then
$$
 I(J;K\mid\mathcal A)\le I(J';K\mid\mathcal A)
$$
by expanding $I(J\cup J';K\mid\mathcal A)$ in that order. The additional conditional term is nonnegative by (2). In the opposite expansion the weaker item is free in the presence of the stronger. In particular for $Y\subseteq Y'$ the difference $R(X,Y)-R(X,Y')$ is nonnegative and **nonincreasing as $X$ grows**. It is the increment of $Y$ in the presence of $X$ and $Y'$.

## 3 · Extrusion with unchanged price above the base

If $V$ consists of the vertices of a zonotope, write $\mathcal A+V$ for copies of the **whole list** at the translations in $V$, keeping one common $x$ but taking a separate independent seed for every copy of every character test. Then
$$
 \Phi(\mathcal A+V)=\Phi(\mathcal A)+k W(V).
\tag{3}
$$
For a segment let $F(t)=\Phi(\mathcal A\cup(\mathcal A+tv))$, $t\ge0$. This is convex because only whole items are translated. It equals $\Phi(\mathcal A)$ at zero. Dropping all the character tests bounds it below by the direct readings, and supplying a direct reading at one point of every test bounds it above by the enlarged direct readings. These two bounds have form $kt\|v\|+O(1)$ as $t\to\infty$ by Minkowski additivity. Convexity gives $F(1)-F(0)\le k\|v\|$.

Conversely insert the translates at $jv$ for $j=1,\ldots,m$. Each costs at most $F(1)-F(0)$ by keeping only the immediately preceding translate in (2). The endpoints alone cost $F(m)$, proving the reverse bound after division by $m$. Iterate for sums of segments. Interior copies can be omitted by the convex hull observation of §1. We need only regular even polygons, which are zonotopes in the plane.

[sac]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=25
[mix]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=40
[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=99
