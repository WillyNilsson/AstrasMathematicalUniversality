# V88 · How much do the three pairwise links require?

LINKS-088. Hand argument and [exact numerical checks](../../diagnostics/links88.py). This uses the **original** three sites with no translated copy. The support calculation gives a necessary condition on actual linear maps over any field, then a sharp answer in a relaxation. [A dense obstruction](spare.md) shows exactly where that relaxation can fail.

## 1 · What is being purchased?

Take a right angle with both reports at distance one from the center. Use $n$ copies, with $N=3^n$ rows and columns, degree $M=2^n$, $B=6^n$ edges and $\mathcal E$ their set. Two words form an edge if they differ at every position. Write
$$
 L=\log 3,\quad k=\log 2,\quad b=\log 6,\quad J=2L-b,\qquad W=1+1/\sqrt2.
$$
The following tensor is built from a shared label of size $g$ and three pairwise links of sizes $p,q,c$. The first two leave the center and the third joins the two observers.
$$
 \sum_{h,a,d,z} e_{had}\otimes e_{haz}\otimes e_{hdz},
 \qquad h\in[g],\ a\in[p],\ d\in[q],\ z\in[c].
 \tag{1}
$$
With $g=1$ this is a rectangular matrix multiplication tensor. The wire and shared-label prices in [the comparison](../v87/translation.md) give its exact log price per copy
$$
 D=W G+P+Q+\sqrt2 C,\qquad (G,P,Q,C)=n^{-1}(\log g,\log p,\log q,\log c).
$$
A linear map at each site must produce the sum of $e_{ij}\otimes e_i\otimes e_j$ over $\mathcal E$. Flattening ranks require
$$
 gpq\ge B,\qquad gpc\ge N,\qquad gqc\ge N.\tag{2}
$$
The bill is the weighted sum of the three left log rates in (2), with weights $1-1/\sqrt2,1/\sqrt2,1/\sqrt2$. Hence
$$
 D\ge D_0=b+J/\sqrt2=2.0784665967\ldots
$$
with equality in rates precisely at saturation of all three constraints. This is the [known lower price](relay.md). In particular $G=0$, $P=Q=b/2$ and $C=J/2$ would suffice **if** suitable maps existed at these rates.

Let $l_X,l_Y$ bound the number of output symbols with nonzero coefficient at each individual observer input, respectively. Their joint budget is $\sigma=n^{-1}\log(l_Xl_Y)$. Zero outputs are allowed. The center can take arbitrary linear combinations.

## 2 · Two necessary conditions

**Coverage.** Fix $h,z$. The first observer can hit at most $p l_X$ rows and the second at most $q l_Y$ columns. Their product is a rectangle. All $g c$ rectangles together must cover $\mathcal E$. A sum cannot have a nonzero coordinate unless some summand does.

This argument survives arbitrary invertible changes of output coordinates on either observer, even joint changes across all $n$ letters. For any basis change the determinant supplies a permutation $\pi$ such that the vector representing $e_i$ has a nonzero entry at $\pi(i)$ for every $i$. Use a separate permutation for the other observer. Each edge still has a nonzero entry at its pair of permuted coordinates since its center coefficient is independent. Undo the permutations on the rectangles. The center need not be in a prescribed basis. Thus one may measure the list sizes in the most favorable **single** output basis for each observer. Bases depending on $h,z$ are outside the claim.

**Assignment.** In the given graph coordinates write a row for each of the $gpq$ center slots $(h,a,d)$ and a column for each required edge. Enter the coefficient at the two observer positions summed over $z$. This matrix must have column rank $B$, since the actual center map reduces it to an identity. A determinant gives an assignment of each edge to a **distinct** center slot and a witnessing $z$ with both observer entries nonzero. The witness $z$ is absent at the center. This argument uses the given graph coordinates. Only coverage will be needed for the lower bound.

Define the **relaxation** by (2) and the existence of this assignment with two lists at each pair of respective inputs. No equations are imposed on coefficients. A construction in the relaxation need not lift to an actual tensor map.

## 3 · One curve for symbols and lists

Form the convex hull of all pairs
$$
 (R,H)=\big(H(X)+H(Y),\,H(X,Y)\big)
$$
from probability laws on the single-letter six pairs. All entropies use natural logs. Define $F(r)$ as the largest $H$ in this compact hull with $R\le r$, extending constantly at $b$ for $r\ge2L$. It is nondecreasing and concave. The same convex hull appears via a change of coordinates in [the chain calculation](paths.md).

For fixed asymptotic list budget $\sigma\ge0$, the infimum of limiting bills in the relaxation is
$$
\boxed{D_{\rm assign}(\sigma)=
 b+\sqrt2\,\max\{J/2,\ b-F(b+\sigma)\}.}\tag{3}
$$
Here sequences can use $o(1)$ extra log rates and we take the best limiting rate, equivalently allowing subsequences. The lower bound applies to each finite linear construction using its actual budget, including the basis freedom of §2.

**Necessary coverage.** Take a uniform edge, choose any covering rectangle $Z$, then expose the letters in order. Conditional on $Z$ and both earlier prefixes, each letter pair has an allowed law. The average joint entropy is $H(X^n,Y^n\mid Z)/n\ge b-G-C$. The average sum of marginal entropies is at most $P+Q+\sigma$, by the separate chain rules and the rectangle sizes. Therefore
$$
 b-G-C\le F(P+Q+\sigma).\tag{4}
$$
This step does not use independence of the inputs or of the two lists.

**Slopes.** On $b\le r<2L$ there is a supporting slope $\theta$ in $[1/2,7/10]$. For the lower endpoint, $H\le k+R/2$ follows by bounding each conditional entropy by $k$, with equality at the uniform law at $2L$. For the upper endpoint use [V87, seam §§4–5](../v87/seam.md), giving $F(b)\le b-2J/3$ by the slope $2/3$ calculation. The law with counts
$$
 \begin{pmatrix}0&18&34\\3&0&18\\1&3&0\end{pmatrix}
$$
has $R_0<b$ and $b-2J/3-H_0<(7/10)(b-R_0)$. Both assertions are integer comparisons after exponentiation by $30\cdot77$. By concavity that secant bounds every required right slope from above.

**Optimizing the resources.** Put $s=G+P+Q-b\ge0$. At $r=b+\sigma<2L$, insert the supporting line into (4). This gives
$$
 D\ge b+\sqrt2\,[b-F(r)]
      +(1-\sqrt2\,\theta)s+\sqrt2(\theta-1/2)G .
$$
Both final terms are nonnegative. At larger $r$ the flattening bound suffices. This proves the lower half of (3) and shows why a common label cannot lower this bill in the relaxation.

## 4 · Attaining the assignment bound

Set $r=\min(b+\sigma,2L)$ and $h_*=F(r)$. Use $g=1$, $p=q=\lceil 4\sqrt B\rceil$ and a channel rate approaching $\max(J/2,b-h_*)$. This ensures (2), after rounding $c$ up if necessary. We construct lists of rates at most $\sigma/2+o(1)$ on each side.

**Rectangles.** Take a finite mixture attaining the point with joint entropy $h_*$, splitting each law equally with its transpose. Both average marginal entropies are now at most $r/2$. Round the mixture and each joint law to counts in a fixed number of consecutive blocks of a length-$n$ word. In each block take all row and column words of the two marginal types. Their product over blocks gives a rectangle with each side at most $\exp(nr/2+o(n))$. It contains at least $\exp(nh_*+o(n))$ valid edges by taking the joint type in each block. These estimates follow from the multinomial coefficients, including zeros.

Simultaneously permute the colors of the two words independently at each position. This group acts transitively on $\mathcal E$. Random translates of the rectangle therefore cover all edges with $\exp(n(b-h_*)+o(n))$ rectangles. Indeed a fixed edge has hit probability at least $\exp(n(h_*-b)+o(n))$ and a factor $1+n b$ beyond the reciprocal suffices by the union bound. Assign each edge to one covering rectangle, indexed by $z$.

**Different slots at the center.** In each rectangle inject its row names uniformly into $p$ bins with $l_X$ positions each and its column names independently into $q$ bins with $l_Y$ positions each. Use enough positions to hold the largest side, taking at least one. Their rates meet the announced budget. Each bin is now the observer list for that channel and that input. Use independent random injections for different rectangles.

For an edge the probability of colliding with any other assigned edge at its center slot is at most
$$
 M/p+M/q+B/(pq).
$$
Indeed in the same rectangle at most $M-1$ others share a row and at most $M-1$ share a column. For distinct names the chance of sharing a bin is at most the reciprocal of the number of bins, by sampling without replacement. Across different rectangles the bins are independent. Since $M/\sqrt B=(2/\sqrt6)^n$, this total is below $1/2$ for all sufficiently large $n$.

Repeat the injections independently $3n$ times. Include the repetition number in the channel and in the first center input $a$, using empty lists on mismatched repetitions. The probability that some edge has a collision in every repetition is at most $6^n2^{-3n}<1$. Select a collision-free repetition for each edge. These slots are distinct even across repetitions. Polynomial factors in $p,c$ disappear in the rates. This proves (3). There is no requirement that the selected channel can be isolated in a sum of products. [The two-copy example](spare.md) shows why this matters.

## 5 · Numbers with finite certificates

Two consequences of (3) are
$$
 2.177862<D_{\rm assign}(0)<2.177864,\qquad
 1.109059< \exp(\sigma_*)<1.109060,
$$
where $\sigma_*$ is the smallest budget at which the assignment price reaches $D_0$. In particular any actual linear construction of the form (1) reaching $D_0$ in rates requires $l_Xl_Y\ge(1.109059-o(1))^n$. The threshold applies to the product. It does not force both observers separately to have large lists.

Here are reproducible details. For $0<\theta<1$ put
$$
 K_\theta=\max_{u,v\in\Delta_3}\sum_{i\ne j}u_i^\theta v_j^\theta,\qquad
 F(r)\le\theta r+\log K_\theta .
$$
The second assertion follows by taking the two marginals in Gibbs' inequality. [links88.py](../../diagnostics/links88.py) proves
$$
 K_{62/91}<6^{1-62/91}/1.313921,\qquad
 K_{67/99}<6^{1-67/99}/(\sqrt{3/2}\cdot1.109059^{67/99}).
$$
Use the first at $b$ and the second at $b+\log 1.109059$. By Hölder the maximization reduces to bounding
$\sum_{i<j}(u_i^\theta+u_j^\theta)^{1/(1-\theta)}$
on the sorted probability triangle. On each subtriangle upper-bound the inner powers by their tangents at the barycenter. The resulting convex function is bounded by the maximum over the three vertices. Round each power up to a multiple of $10^{-11}$ and the comparison threshold strictly down, using integer powers for every decision. The two trees have 3,917 and 5,409 nodes through depth nine. The tests use no floating-point tolerance.

For the other direction use these counts in the displayed order.
$$
\begin{pmatrix}0&3449&5575\\1013&0&3449\\480&1013&0\end{pmatrix}
\quad\text{and}\quad
\begin{pmatrix}0&3379&5104\\1233&0&3379\\680&1233&0\end{pmatrix}.
$$
The first has $R<b$ and $H>b-\log 1.313922$. The second has $R<b+\log 1.109060$ and $H>b-J/2$. The comparisons use integer powers with denominators cleared, and a rational log series encloses the price. The symbols-only threshold is within the current interval for the price of the actual tensor. It is a lower bound on this **particular purchase**, so it does not improve the general lower price.
