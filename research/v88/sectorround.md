# V88 · Splitting fractional requests without moving their totals

[Statement](sector.md) · [Final integer step](sectorbasis.md)

## 1 · Closed envelope

For every nonzero sector use the vector $(m,j,c(m,j))$ with length, totals and price. Take the closed convex cone they generate together with $(0,0,-1)$, denoted by $C$. At a feasible target $(n,k)$ in the range of the theorem, the highest last coordinate in $C$ is exactly $nL(k/n)$.

Indeed any finite pressure bounds the cone from above by a linear functional with coefficient one on price. Such a pressure exists by the degree bound for exterior powers or a strict score gap for linear symmetric powers. Conversely, strictly separate any point above the cone over $(n,k)$. The price coefficient of the separator is nonnegative by the downward ray and cannot be zero since an actual sector over $(n,k)$ exists by [the terminal construction](sectorbasis.md). Normalize it to one, obtaining the inequality $z+t\cdot j\le a m$ throughout $C$. Then $a\ge\Phi(t)$ and the separated point has price above $nL(k/n)$. This proves the assertion even for unbounded degree sets.

Take finite nonnegative real mixtures approaching this top point, with lengths $l\to n$ and totals $k'\to k$. Drop downward rays, which can only improve the value. In what follows we only need the resulting lower bound for the mixtures. All degree entries are nonnegative. Put $K'=\sum_i k'_i$.

## 2 · Equalizing the lengths

For a sector split into blocks of fixed positive lengths, projecting to the totals in the blocks yields the product of those sectors. In exterior powers the reordering sign is fixed by the block totals. In symmetric powers we work without markers, so the entries factor exactly. Reversing the projection is a sum over block totals of such products included by local integral maps. Consequently the price lies between the best sum of block prices and that sum plus $\Delta\log N$, where $N$ counts possible tables.

For each atom $(m,j)$ of weight $\gamma$, take $n$ copies and impose total $nj$ over length $nm$. Its price is at least $n c(m,j)$. Split this large sector into $m$ blocks of length **exactly $n$**. For each leg $i$ there are at most
$$
 \binom{nj_i+m-1}{m-1}\le\left[e(1+nj_i/m)\right]^m
$$
choices, by increasing both binomial arguments by one and using $m!\ge(m/e)^m$. Write $|j|=\sum_i j_i$. Use the best nonzero table, taking each of its length $n$ blocks with weight $\gamma/n$. Lengths and degree totals are preserved. The loss is at most
$$
 s\Delta\,(\gamma m/n)\left[1+\log(1+n|j|/m)\right].
$$
Sum and apply concavity of the logarithm with weights $\gamma m/l$. The total loss is at most $s\Delta(l/n)[1+\log(1+nK'/l)]$, tending to $s\Delta[1+\log(1+K_0)]$. No bound on a single atom's degrees or a remainder of short length was needed.

## 3 · Keep only a few fractional blocks

On the finite list of available blocks maximize price by varying nonnegative weights subject to the same length and the same $s$ totals. The polytope is compact as each length is positive. At a vertex at most $s+1$ weights are nonzero by linear dependence. Keep the integer parts permanently aside and let the residual weights range in $[0,1)$.

For every fractional block of length at least two, split into the two nearest half lengths. A block with totals $j$ has at most $\prod_i(1+j_i)$ possible tables. Keep a best split, giving both children the parent's weight. Leave singletons alone. For any one level of splits, with parent weights $\beta$,
$$
 \text{loss}\le s\Delta\sum\beta\log(1+|j|)
 \le s\Delta(s+1)\log(1+K').
$$
For the last inequality pad the weights to $s+1$ with zero degree and apply Jensen, using $\sum\beta |j|\le K'$. Reoptimize the fractional list **only**, for its own residual length and totals, then keep the new integer parts. After at most $h=\lceil\log_2 n\rceil$ levels all remaining fractions have length one. This bounds the loss even if an individual symmetric degree tends to infinity while its weight tends to zero.

## 4 · Returning from the closure

The retained integer blocks range over a finite set along this approximating sequence. They have bounded total length and bounded total degree since the targets converge and all contributions are nonnegative. Pass to a subsequence where the entire retained integer list is constant. The remaining length converges to an **integer** $m\ge0$, and the remaining totals converge to an integer vector.

In the exterior problem all unit types are among a finite set. Pass to limiting weights on these bases. The terminal price converges with the weights. In the symmetric problem aggregate a least-cost contributing monomial for each remaining singleton with its fractional weight. These aggregate flows have bounded total, even if $m=0$. Pass to a convergent subsequence of flows. Since each singleton price is a scalar with nonarchimedean or trivial valuation, it is at most minus the cost of the chosen monomial. The same upper bound passes to the limit. This handles escape to infinity in degree **without** inferring that zero remaining length forces zero degree.

[The terminal construction](sectorbasis.md) now produces an actual length $n$ system at exactly $k$, losing at most $rs\Delta\log(1+K_0)$ more for symmetric powers and zero more for exterior powers. Recombination is the projection lower bound in §2. Adding the three losses yields (2).
