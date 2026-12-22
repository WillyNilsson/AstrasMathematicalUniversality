# V88 · From separate small averages to one limiting map

[Statement](move.md) · [Arithmetic application](moveprogram.md) · [Lean declarations](movechecks.md)

## 1 · A compact action lemma

Let an additive commutative monoid $G$ act on a compact Hausdorff space $X$, each $\tau_g$ continuous. Let $f_i:X\to[0,\infty)$ be any collection of continuous functions. Assume for each $i$ there is $g_i$ with
$$
 \forall x\in X,\ \forall\epsilon>0\quad\exists n\ge1:\qquad
 \sum_{j=0}^{n-1} f_i(\tau_{jg_i}x)<n\epsilon .
\tag{85}
$$
Here $x$ ranges over $X$ and $\epsilon$ over positive reals. Write $X_0$ for the common zero set. The first claim is that there exists $P$ in the pointwise closure of the translations such that $P(X)\subseteq X_0$.

Fix one function and direction. Apply (85) with $\epsilon/2$. For a fixed $n$ success is an open condition. Compactness supplies a uniform upper bound $N$ on the first successful length. To estimate a sum of length $m$, concatenate successful initial intervals, each time starting at the next point. A last incomplete interval costs at most $N\epsilon/2$ by nonnegativity. The total is at most $(m+N)\epsilon/2$. In particular **all** lengths $m\ge N$ give average at most $\epsilon$, uniformly on $X$.

For a finite set of functions, take the sum of one such list of displacements per function, with all independent combinations and with repetitions. For any one function hold the other displacements fixed. Commutativity lets them act first on the starting point. The bound just proved therefore holds for the full list and all the functions.

Consider now any finite set of pairs $(i,x)$. The average over this list of the sum of the corresponding $f_i(\tau_a x)$ is at most the number of pairs times $\epsilon$. Some individual displacement does as well. In the compact pointwise closure of the translations in $X^X$, each such sum of evaluations has minimum zero by continuity and nonnegativity. The finite intersection property gives the asserted map $P$, simultaneously on every pair. No topology on the monoid is needed.

## 2 · Which information is preserved

For $(x_j)\in X^J$ the evaluation map $F\mapsto(F(x_j))$ is continuous in the product topology. Thus membership in any common closed restriction that holds along these translations passes to $P$. This includes restrictions that are lost under averaging. Also $P$ fixes every point fixed by all translations. Each individual translation is continuous, so commuting with it passes to $P$. If all of $X_0$ is fixed, then $P^2=P$ and $\tau_aP=P\tau_a=P$.

To apply this to [the arithmetic choices](move.md), take the functions
$$
 f_{i,e,r}(x)=2r-d_x(-re,re)
$$
at positive integer radii, both axes, and all components. They are continuous. Use direction $g=S_i^{-1}(2re)$ for this one function. For $R>4r$ take $m=\lfloor R/(2r)\rfloor$. The $m$ contiguous short wires starting at $-re$ and centred at $2jre$ fit in the large wire. By composition, using Euclidean upper bounds on the two end pieces,
$$
 \sum_{j<m} f_{i,e,r}(\tau_{jg}x)\le 2R-d_x(-Re,Re).
$$
Since $m\ge R/(4r)$, (83) implies (85). This argument uses a separate direction and a separate good length for each test. The cut to one dimension is why a common subsequence of good radii is unnecessary.

Zero expected deficits put the entire support of each law on equality for the countable wire tests. By [anchors](anchors.md) these force all the label values, and [localorbit](localorbit.md) gives individual translation invariance by convexity along common translations and position-independent bounds. All points of $X_0$ are therefore fixed. If extra data move even after normalization, the first claim and preservation of closed relations still apply, but the retraction conclusion on that enlarged space requires separate fixedness.

## 3 · The two formulas for readings

If $u(\tau_a x)\ge b$ for all $a$, continuity gives $u(Px)\ge b$. Conversely an exact point is fixed. This proves the first equality of (84).

Write $B=\max_{X_0}u$. Given $\epsilon>0$ there is a finite $I$ and $C\ge0$ such that
$$
 u(x)\le B+\epsilon/2+C\sum_{i\in I} f_i(x)
$$
for all $x$. Indeed the strict inequalities with variable finite sets and positive integer $C$ cover $X$. On $X_0$ no penalty is needed and off $X_0$ one of the $f_i$ is positive. Take a finite subcover, a union of indices and the largest $C$. Use §1 with target $\epsilon/(2+2C|I|)$ on this finite list. Averaging the displayed bound proves the upper inequality in (84). Evaluating at a fixed maximizer proves the reverse. This is a finite approximation statement and gives no general effective rate.
