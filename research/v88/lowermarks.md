# V88 · Exact retention of chosen tensor values

[Statement](lower.md) · [Construction](lowerproof.md) · [Scope](lowerchecks.md)

## 1 · What is the least loss?

Let $\mathcal C_F$ consist of all modular flats $G\le F$ on the rational plane, without any further minimality or homogeneity requirement. Write $U_R=D_R(2)$ on the two axes at distance $R$ from the origin. Fix a nonzero placed rational tensor $X$ and a real threshold $b$. We may clear its denominator. On larger sets pad with trivial legs, including on the supply side if needed.

**Marked criterion.** There exists $G\in\mathcal C_F$ with $G(X)\ge b$ if and only if for every integer $R\ge1$, every finite site set $S$ containing the sites of $U_R$ and $X$, all integers $k\ge0,n\ge1$ and all nonzero integral supplies $Y$ on $S$,
$$
 (U_R^k X)^n\preceq_M Y
 \quad\Longrightarrow\quad
 F(Y)\ \ge\ n(4kR\log 2+b).
 \tag{2}
$$
In particular when $\mathcal C_F$ is nonempty,
$$
 \boxed{\quad\max_{G\in\mathcal C_F}G(X)=
  \inf_{R,S,k,n,Y}\left[\frac{F(Y)}{n}-4kR\log2\right].\quad}
 \tag{3}
$$
The infimum uses only the comparisons in (2). The least possible loss is $F(X)$ minus (3). The infimum is finite when the family exists, bounded below by zero and above by $F(X)$.

**Proof.** Necessity follows by applying $G$ to the comparison. For sufficiency fix $S,R$ and use the notation of [the selection proof](lowerproof.md), with $V=U_R$ and $H=F$. Assumption (2) gives $p(V^k X)\ge kH(V)+b$. The reverse bound $p(V^k X)\le k p(V)+p(X)$ forces $p(V)=H(V)$ by letting $k$ increase. The shift $p_V$ therefore has $p_V(X)\ge b$, $p_V(V)=H(V)$ and $p_V(XV)=p_V(X)+p_V(V)$. Apply minimal selection below $p_V$ with the single anchor $XV$. Additivity and the two upper bounds force equality separately at $X$ and $V$. This is [`V88.Lower.marked`](lean/V88/LowerMark.lean). The finite intersection argument of [§4](lowerproof.md) now includes the closed condition $G(X)\ge b$. Keep $X$ in its given placement at every radius. This proves (2). Taking $b$ equal to the infimum proves (3). No choice of a separately optimizing function at a second tensor entered the proof.

## 2 · Preserving a list and distinguishing one rule from a supremum

For any finite list $X_i$ form their tensor product $X$, grouping over the union of the sites. Since the deficits $F(X_i)-G(X_i)$ are nonnegative, one $G$ preserves every $F(X_i)$ if and only if (2) holds at $X$ with $b=F(X)$. Repetitions give integer weights. The test for an arbitrary set of desired equalities is the test for each finite sublist by compactness. This includes uncountable sets of placements. No assertion about a maximizer of all *separate* readings is needed.

For $B(X)=\max_{G\in\mathcal C_F}G(X)$ and nonempty $\mathcal C_F$,
$$
 B(X)+B(Y)-B(XY)=
 \min_{G\in\mathcal C_F}
 [(B(X)-G(X))+(B(Y)-G(Y))].
$$
Consequently $B$ is a single modular flat if and only if $B$ is product additive. Sufficiency follows by simultaneous maximization on finite products and compactness. For $B=F$ the criterion is just modularity of $F$. This parallels [the local question](stable.md). A drop from $F$ to $B$ and failure of product additivity of $B$ are different tests.

## 3 · Why product tests and unbounded repetitions are present

Here are controls in the abstract model. They are **not counterexamples among flats**. Take triples $(h,i,j)$ of nonnegative integers with $h\ge\max(i,j)$. Products are coordinatewise sums, joins coordinatewise maxima, and $X\preceq Y$ compares just the last two coordinates in the usual direction. Put $H=h$, $C=0$. The weak hypotheses of [the lemma](lowerproof.md) hold. The least supply cost is $p=\max(i,j)$, attained by lowering $h$ to that maximum.

* The crossing analogue $(1,1,1)$ retains its full value, but $H$ fails monotonicity on $(1,0,0)\preceq(0,0,0)$. Thus minimality cannot simply be dropped in an argument using only the abstract rules.
* The two coordinates $i,j$ are additive choices. On $(1,1,0)$ and $(1,0,1)$ the separate maxima are one apiece, while the maximum on their product is just one. No single admissible choice achieves both.
* For $V=(L,L,L-1)$ and $X=(L,0,L)$ with integer $L\ge1$, one has $p(V^k X)-kH(V)=\max(0,L-k)$. Testing $b=1$ passes for every $k<L$ and fails first at $L$, even allowing every power $n$ at each tested $k$. There is no universal finite cutoff for $k$ at this level of generality.

These controls explain which parts of an unrestricted converse would have to use more geometry or arithmetic. They give no evidence for a strict separation of the actual classes of flats.
