# V88 · Reading the ratio

[Statement](quadgrid.md) · [Proof](quadgridproof.md) · [Checks](quadgridchecks.md)

Here $\log\lambda$ measures coefficient magnitude. It is comparable to the maximum bits per coefficient at the scales used in the test. It does not measure storage for writing the entire array or the computational cost of finding a row.

## 1 · What becomes sufficient

For any fixed $\epsilon>0$ take $A=t^2$ with $t=\log P$. Suppose that at arbitrarily large sizes one can always distinguish the crossing from every such discounted $U$ by killing $U$ with an integral row that reads **any nonzero value** on the crossing and has norm at most
$$
 \exp\big(t^2/\log(t+2)\big).
$$
If this holds for every $\epsilon$ separately, the negative alternative in [the theorem](quadgrid.md) is impossible. The positive alternative then gives a single unit reading of polynomial size for each candidate, for all sufficiently large $P$. The good sizes in the premise may depend on $\epsilon$. The bound in the premise grows faster than every power of $P$.

Equivalently, a bound $e^{\gamma t^2}$ for each $\gamma>0$ on arbitrarily large sizes depending on $\epsilon,\gamma$ suffices. For fixed $\epsilon$ this means the lower limit in the ratio is zero. A fixed positive $\gamma$ alone has not been shown sufficient, because the loss in (23) is allowed to be arbitrarily small. For arbitrary nonproportional arrays the elementary two-coordinate bound only gives $\gamma=1$.

## 2 · Two checks on the scale

* At $A$ proportional to $t$, an upper bound $\lambda_P\le C_K P^{11}$ by itself only bounds the ratio by a constant. For a conclusion of zero from this estimate one needs $A/t\to\infty$.
* For very large $A$ the elementary [rank-one example](unitrowproof.md) defeats any polynomial bound on $\lambda_P$ even though it has zero price. Write $s=P^2$, $B=2^k\ge2$ and $U_{ij}=B^{s-1+i-j}$. We have
  $$
     B/s\le\lambda_P(U)\le\sqrt{B^2+1}
  $$
  for rational integer rows. The lower bound is the radix argument in [ascentrows §3](ascentrows.md). For the upper bound take one matching entry minus $B$ times the entry on the adjacent upper diagonal. The Euclidean norm of $U$ lies between $B^{2s-2}$ and $sB^{2s-2}$. The ratio of log lengths here tends to $1/(2s-2)$ for fixed $P$ as $k$ tends to infinity. Thus growing examples with a fixed fractional gap in (22) would require a different mechanism.

The upper end $t^2$ in the negative alternative comes from a two-dimensional array with $m$ boundary wires per direction and $m^2$ cells. We have no impossibility statement for larger scales. The positive alternative alone extends further. For instance the loss threshold of [unitrowfield](unitrowfield.md) is still $o(t)$ if $\log(1+A)=o(t)$.

## 3 · Why the two readings should be distinguished

For $D=(1,0)$ and $U=(1,2)$ the shortest nonzero reading up to sign is 2. There is no odd reading at any size. This is just a linear example. The grid proof does more than produce a proper ideal of short readings. It forces that ideal to be zero. Therefore it is enough to find a single nonzero reading to challenge the negative alternative. A possible route is to search for short linear dependencies among contractions of the proposed substitute, and check whether the same dependencies hold on the crossing.
