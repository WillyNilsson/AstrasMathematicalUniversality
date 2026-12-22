# V88 · Reading a failure of additivity from a finite pair

[Statement](stable.md) · [Local envelope](minorants.md) · [Exact matching](matched.md)

## 1 · One place, one integral construction

Fix the notation of [the statement](stable.md). A tensor is primitive at $v$ here if its largest entry has absolute value one. It need not be primitive elsewhere. Work first with integral tensors $T,Z$ that are primitive at $v$. Every nonzero ground tensor reduces to this case. Divide by a largest entry at $v$ and clear the remaining denominators by a scalar in $O_K$ outside $\mathfrak p_v$, available by localization. The exact scalar shift cancels in
$$
 \Delta(T,Z)=F(T)+F(Z)-F(TZ)\ge0,
$$
where juxtaposition denotes tensor product. The inequality and exact powers follow from [regularization](minorants.md). Also $F(TZ)\ge F(Z)$ by projection to a unit entry of $T$.

Adjoin a distinguished row index of dimension one to $T$, keeping all the original indices as columns and at their original positions. Use a fixed point of the plane for the new index; grouping an already coincident site is allowed. Let $U$ be the identity from those columns to the row index enlarged to their full size. Denote $u=H(U)$, known as a sum of wire values. Let $J$ have just one entry 1 and all others zero in the same format as $T$. For $s\ge0$ let $E_s$ be a column consisting of any finite generating list of the ideal $\mathfrak p_v^s$, with $E_0=(1)$. Write $E_s X$ for the row stack of the multiples of $X$ by its entries. Set
$$
 G_t=[T;E_t U],\qquad J_t=[J;E_t U],\qquad t\ge0.
$$
Both have full column rank. Away from $v$ the ideal has a local unit generator among the listed entries. Each stack is then integrally equivalent by row maps to $U$. At $v$ the ideal column is equivalent to one local scalar of order $t$ by projection to an entry of minimum order and multiplication back by integral ratios. This uses only ground elements in the valuation ring. In particular $E_s$ contributes $-s\alpha$ to $F$ at $v$, even after arbitrary tensor multiplications. No principal ideal hypothesis is needed.

For $r\ge1,m\ge0$ apply [the simultaneous matching (25)](matched.md) to
$$
 X=E_m G_t^{\,r},\qquad Y=J_t^{\,r}.
$$
The powers are tensor powers. The resulting pair $\widehat X,\widehat Y$ has all the equalities required in [the statement](stable.md). After multiplying both by a common $Z^i$, integral row equivalences still hold by tensoring the maps with the identity. Orthogonal equivalence also persists. The coefficient house masses still agree because each original block entry multiplied by **any** coefficient of $Z^i$ is multiplied by rational integers whose sums match. There is no assumption of multiplicativity of the house.

For $i\ge0$ the reported answer is exactly
$$
 m\alpha+F(J_t^r Z^i)\le F(G_t^r Z^i).
\tag{29}
$$
This is the test family used below, including all primitive inputs and parameters. The criterion also holds if one enlarges the family to all pairs having the stated cancellation properties. For the reverse implication the displayed family suffices.

## 2 · Two endpoints force a finite reversal

For $V=T$ or $J$, let $R_t(V)=[V;E_t U]$. Fix any common primitive tensor $Z$. With $b>0$ an upper bound for the width of the support of the two blocks after taking the product with $Z$,
$$
 0\le F(R_t(V)Z)-F(VZ)\le b\exp((u-t\alpha)/b).
\tag{30}
$$
Indeed projection gives the lower bound. The second block has price at most $u+F(Z)-t\alpha$ by subadditivity. The first is at least $F(Z)$. Apply the ordinary soft sum bound for $F$ to the zero-padded blocks, followed by $\log(1+x)\le x$. At zero width one may use any positive upper bound. This proof survives a fixed supremum with common bounds. For expectations of individual normalized prices apply the bound before averaging.

Take a single $b$ large enough for $Z$ and the unit context. At $i=0$ the right side of (29) minus its $F$-term on the left, divided by $r$, tends to $F(T)$. At $i=r$ it tends to $F(TZ)-F(Z)$ by exact powers. Each difference is within the right side of (30) of its limit, since both errors are one-sided.

If $\Delta(T,Z)>0$, choose $r>2\alpha/\Delta$ and $t$ making the error in (30) strictly below $\Delta/4$. There is an integer $m\ge0$ with
$$
 F(TZ)-F(Z)+\Delta/4 < m\alpha/r < F(T)-\Delta/4.
$$
Thus the answer at 0 is yes and the answer at $r$ is no. Some step $i\to i+1$ loses a yes. Conversely, if $F(VZ)=F(V)+F(Z)$ on all inputs, both sides of (29) increase by the same amount at every step. We have proved
$$
 \boxed{\quad\text{stability for }Z
 \quad\Longleftrightarrow\quad
 \forall T,\ F(TZ)=F(T)+F(Z).\quad}
\tag{31}
$$
It suffices in (29) to take $i<r$ when looking for a single failure. In the case of ties the criterion uses weak order, but the two endpoint inequalities constructed from a gap are strict. The argument needs only a transition from a weak yes to a strict no.

## 3 · Binary wires and agreement of values

For a single two-site wire $W$ the matrix formula gives $F(W)=H(W)$ without assuming a normalized local price exists. Suppose (31) holds for the two binary wires at each radius $n$. Add them $n$ times each. For $D_n$ in [the two-axis result](anchors.md), the product of those two wires to the $n$th power, this yields
$$
 F(TD_n)=F(T)+4n^2\log 2\qquad\text{for every }T.
$$
Taking $T=1$ gives the existence premise of [anchors §1](anchors.md). Its limit formula now gives $B(T)=F(T)$. Conversely every normalized price gives $H(W)$ on each such wire. Taking the maximum after multiplying by $W$ translates it by the same constant. This gives (31) whenever $F=B$.

When the normalized class exists, the actual shortfall has the formula
$$
 F(T)-B(T)=\lim_{n\to\infty}\big(F(T)+F(D_n)-F(TD_n)\big).
$$
A positive shortfall therefore forces a finite failure at one stage of a product of the specified binary wires. The existence and limit passages use the [hand arguments for the two axes](anchors.md), including the arithmetic-to-geometric interface. The abstract limit implication in [GateWires](lean/V88/GateWires.lean) assumes the limit relation.

## 4 · Arbitrary multipliers and agreement of witnesses

By (31), stability for all common multipliers is exactly product additivity of $F$. It implies the first row of the table already. For any finite list $T_1,\ldots,T_k$ choose a normalized price attaining the maximum on their product. Its additivity and $F(T_i)\ge P(T_i)$ imply equality at every factor. Compactness of the normalized class in the topology of ground evaluations gives one maximizer on every input. Alternatively the additive unpinned $F$ is itself a minorant attaining the wire values and is normalized by [anchors §3](anchors.md). The converse follows from additivity of a single normalized price.

If a law has every mean equal to $F$, the means are additive, so the same criterion applies. Moreover every evaluation is bounded above by $F$. For a Radon law its support is contained in the closed maximizing set of each coordinate, since the nonnegative continuous difference has expectation zero. Their intersection consists of the same single ground function, without taking an uncountable intersection of probability-one events.

Finally a specific gap $\Delta(T,Z)>0$ forces every law on dominated additive prices to lose at least $\Delta/2$ at $T$ or $Z$. The sum of its two mean values cannot exceed $F(TZ)$. This gives a quantitative obstruction even when the location of the larger error depends on the law.
