# V88 · What failure of the square estimate would force on matrix ranks

[Two-sided determinant bound](matrixvolume.md) · [Sharp coefficient and examples](matrixsharp.md) · [Checks and handoff](matrixreadchecks.md)

**Claim for review.** Suppose a geometric rule admits no single modular rule below it. Then at each large alphabet size there would be a cheaper array retaining a fixed fraction of the crossing's matrix rank under **every** bounded integer linear test simultaneously. This includes all ordinary flattenings and arbitrary changes of representation given by such tests. A loss bounded by a constant factor is invisible at the level of log rank divided by log alphabet. Conversely, producing a sufficiently strong rank drop at every such candidate is enough to get a common lower rule.

The precise statement concerns the rational restriction in [quadgrid](quadgrid.md). The inference to a modular rule uses the comparisons and external inputs there. The finite arithmetic part needs no tensor geometry.

## 1 · One finite implication

Let $U,D\in\mathbb Z^X$ with $\max |U_x|\le H$. Let $L$ be a rectangular integer matrix of linear forms on the $X$ coordinates, with
$$
 L(v)_{ij}=\sum_x L_{ijx}v_x,\qquad
 B\ge\max_i\sum_{j,x}|L_{ijx}|.
$$
Allow any finite output dimensions. Write $r=\operatorname{rank}_{\mathbb Q} L(D)$ and $k=\operatorname{rank}_{\mathbb Q} L(U)$. For integers $b,B,H\ge0$, suppose
$$
 \|h\|_1\le Bb,\quad h\cdot U=0\quad\Longrightarrow\quad h\cdot D=0
             \qquad(h\in\mathbb Z^X). \tag{28}
$$
Then
$$
 (b+1)^r\le(2BbH+1)^k. \tag{29}
$$
If (29) fails, a separating $h$ can be taken from **one row** of $L$, by combining its forms with integer coefficients of absolute value at most $b$.

**Proof.** Choose $r$ independent columns of $L(D)$. Feed each vector of $\{0,\ldots,b\}^r$ into these columns of $L(U)$. If two outputs agree, take the difference of the inputs. Each resulting output coordinate is the evaluation on $U$ of an integral form of coefficient sum at most $Bb$. By (28) they all vanish on $D$. Independence gives equality of the inputs. The $k$ coordinates on any spanning row basis of $L(U)$ determine all outputs, and each coordinate is integral of absolute value at most $BbH$. This proves (29). If the count is reversed, a collision gives the promised row by selecting an output coordinate where the inputs differ after evaluation on $D$.

In particular, given $A\ge\log 3$, $s>0$, $h_0\ge0$, suppose all forms of norm at most $e^{2sA}$ pass (28) and $\max |U_x|\le e^{h_0 A}$. For **all** $L$ of row bound $e^{sA}$,
$$
 s\operatorname{rank} L(D)\le (1+2s+h_0)\operatorname{rank} L(U). \tag{30}
$$
Take $b=B=\lfloor e^{sA}\rfloor$, $H=\lfloor e^{h_0 A}\rfloor$. Use $b+1\ge e^{sA}$ and $2BbH+1\le e^{(1+2s+h_0)A}$. The finite estimate, its contrapositive and (30) are [formalized in Lean](matrixreadchecks.md).

## 2 · An equivalent test for the geometric question

Take $t=\log P$ and $A=t^2$. The following is equivalent to (Err) for the rational restriction $F_0$.

> For every $\epsilon,s,c>0$ there are arbitrarily large integers $P$ such that for every nonzero $U\in\mathbb Z^{P^4}$ with $\|U\|_2\le e^A$ and $F_0(U)\le(4-\epsilon)t$ there is some integer linear test $L$ with row bound $e^{sA}$ for which
> $$
> \operatorname{rank} L(U)< c\operatorname{rank} L(D(P)).
> $$

If (Err) holds, [unitrow](unitrow.md) gives a single unit reading on $D(P)$ vanishing on $U$, of Euclidean length at most $128P^{23}$. Viewed as a one-entry test it has row bound $128P^{25}$, less than $e^{sA}$ eventually. It works for all $c$ together. Conversely if (Err) fails, take the constants in [quadgrid (22)](quadgrid.md), and $2s=\eta$. Then (28) holds for the stated budget at a common $U$ at each sufficiently large $P$. Equation (30) with $h_0=1$ contradicts the displayed test for $c=s/(2+2s)$. The same proof works with any schedule $A/t\to\infty$ and $A\le t^2$ eventually.

A useful sufficient condition is to exhibit, on every candidate, a test with $\log(1+B)=o(A)$ and rank ratio $o(1)$ on an unbounded sequence of sizes, uniformly over the candidates at fixed $\epsilon$. For the reverse prediction no list of tests must be prepared before the example. One can choose each matrix **after** seeing $U$.

## 3 · Why both directions of action matter

For a square nonsingular submatrix of $L(D)$ impose both the row and the column bound $B$. Set $M$ equal to the corresponding matrix on $U$. Then (28) implies injectivity on the integer cube for $M$ and $M^\top$. Writing $k'=\operatorname{rank} M$ one obtains
$$
 (b+1)^{2(r-k')}\le
 \frac{\sum_{|I|=|J|=k'}|\det M_{I,J}|}
      {\gcd_{|I|=|J|=k'}|\det M_{I,J}|}
 \le {r\choose k'}(BH)^{k'}. \tag{31}
$$
For the first inequality see [the volume argument](matrixvolume.md). The second follows by expanding determinants, summing over column subsets and then over row subsets. For a fixed row subset the absolute sum over distinct column choices is bounded by the product of those row sums. We can apply the sharper lower bound to $k\ge k'$ as explained in [the limiting calculation](matrixsharp.md). The middle term is invariant under any common rational rescaling that keeps the entries integral. Its denominator retains information at all primes.
