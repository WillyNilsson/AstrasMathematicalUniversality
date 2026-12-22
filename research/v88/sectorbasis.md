# V88 · The last step has to be integral

[Sector theorem](sector.md) · [Splitting proof](sectorround.md) · [Lean boundary](sectorchecks.md)

## 1 · Expense of a fractional packing of bases

Suppose a nonnegative mixture of bases has total mass $m\in\mathbb N$, integral incidence totals $q_i$, and average expenditure summed with these masses given by $\sum_B w_B\alpha(\det B)$. Then one can use **exactly $m$ actual bases** with exactly the same totals at no higher expenditure. This is the representable instance of the integer packing argument for a valuated matroid. Here is a proof to include the nontrivial valuation and small fields.

The case $m=0$ is empty. Otherwise minimize the linear cost on fractional packings with these totals. The sum of the weights must be $m$ since each basis has size $r>0$. By finite linear programming duality take numbers $a_i$ with
$$
 \sum_{i\in B}a_i\le\alpha(\det B)
$$
and equality on all bases used by a minimizer. At a nontrivial place choose them in rational multiples of the uniformizer cost. Indeed after dividing by that cost the constraints and optimal face are rational. Pass to a finite valued extension in which the required fractions occur, and multiply each $v_i$ by a scalar of valuation $-a_i$. Every full minor of the resulting list has nonnegative cost, with cost zero exactly at the tight bases.

Take coordinates in any tight basis. All entries now lie in the valuation ring by Cramer's rule, since each nonzero single replacement is a basis and the chosen determinant is a unit. Upon reduction the bases are **precisely** the tight bases. With trivial valuation just use $a_i=0$ and the original list. Thus the remaining claim is a packing statement over a field with no price left to pay. This reduction is for constructing a partition of the labels. The resulting determinants are evaluated on the original list, with total cost $\sum_i q_i a_i$.

## 2 · Partitioning over a field

Make $q_i$ separate tokens for column $i$, bearing the same reduced vector. Split the weight of each fractional basis equally over all choices of one token of each of its labels. No zero-demand label occurs with positive weight. Each token is now covered with mass one. For any token subset $S$,
$$
 |S|\le m\dim\operatorname{span}(S),
$$
by summing the independent-set bounds on intersections with $S$.

Give each token of vector $v$ the set of its $m$ single-coordinate placements in a direct sum of $m$ copies of the vector space. For any $S$ the combined span has dimension $m\dim\operatorname{span}(S)$. The linear Hall theorem (Rado) therefore picks independent representatives. Here is the short argument implemented in Lean. Among the request sets avoiding a chosen token, take the largest tight set, one whose span has dimension its cardinality. It exists since the empty set is tight and unions of tight sets are tight by submodularity. Some choice of the token lies outside this span. Shrinking this request to that one choice preserves every rank inequality. On taking the token out of any tested set, the remainder either has slack already or is tight, in which case this choice adds one dimension. Iterate to choose singletons. The resulting family is independent.

Color each token by the coordinate chosen for it. In each color the vectors are independent, and there are $mr$ tokens in total. Hence each color is a basis. This argument, including conversion from a fractional covering of the tokens, is in [V88.Demand.pack](lean/V88/DemandMix.lean).

In the exterior rounding problem the last blocks have length one, and their prices are exactly minus the costs used here. Projection to the concatenated blocks gives the desired bound with no rounding loss at this stage. The same argument starting with the entire feasible incidence vector proves existence at every length.

## 3 · Reserving slots in the symmetric problem

Assume $n\ge r$. At the end of [the splitting proof](sectorround.md) we have length $m\ge0$ left, an integral residual degree vector, and a limiting fractional transportation plan bounding the remaining price by minus its cost. Give the edge $(j,i)$ cost $\alpha(c_{ji})$ whenever $c_{ji}\ne0$.

If $m<r$, release $r-m$ copies from the retained integer blocks. Release whole blocks until the next block would exceed the required count. If necessary split just that block once, keeping a best split at loss at most $s\Delta\log(1+K_0)$. For every released block of length $a$ with totals $j$, the price is at most
$$
 -\text{cost of some contributing flow}
 + (a-1)s\Delta\log(1+K_0).
$$
Indeed, after moving to one point use an entry of largest norm. In its expansion some term has at least that norm because the multinomial coefficients are integers. Equivalently one can expand in individual ordered factors. In the trivial case choose any contributing term. The row and tap degrees of that term give a flow. Bringing leg $i$ back costs at most $\Delta\log\binom{j_i+a-1}{a-1}$, with the binomial at most $(1+j_i)^{a-1}$ by specifying the first $a-1$ degrees. The release, including a possible split, costs at most $rs\Delta\log(1+K_0)$ in total.

Add all these flows. The combined integer margins have an integral flow at no greater cost. To see it, on any cycle of fractional edges alternate positive and negative changes, choose a sign not increasing the cost and continue until one more edge becomes integral. Such a cycle exists whenever any fractional edge remains since every vertex then incident to a fractional edge has at least two of them.

Now use a distinct copy for each row. In its copy every tap sends only its assigned amount to that single row. The entry is the product of those powers of the coefficients, with no multinomial factor and no cancellation, so price exactly minus the chosen cost. Pad the unneeded copies with zeros in every exponent. The projection lower bound reassembles the prescribed sector with the retained blocks. The last construction alone proves existence for every feasible request from length $r$ on.
