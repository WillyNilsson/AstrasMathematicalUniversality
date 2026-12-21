# V87 · Constructing the line values from wires

Part of LINE-087 and FLAGS-087. This supplement removes an existence assumption **on the line**. The first two paragraphs of [line.md, §1](line.md) give the rules to be realized. At the end we recover the full direct sum rule on the line. This does not construct an extension to a plane.

## 1 · Local values

Fix the algebraic closure, nonarchimedean place and positive scale of the line theorem. On any ordered finite set of sites, take the infimum of the following costs for an **exact** representation of a nonzero tensor. Use one diagonal wire on each adjacent edge, integral linear maps at the sites, and an optional overall nonzero scalar. Sum the prescribed two-point prices of the wires and the scalar price. At one site this infimum is the log of the maximum entry norm times the scale. Set the value of zero to $-\infty$.

The following elementary observation makes the construction work. For a representation whose only nontrivial output is a matrix between the extreme sites, the sum of input prices bounds its prescribed matrix price from above. Indeed a product of the wire matrices with the integral site matrices is the endpoint matrix. On the $k$th exterior power its maximum entry norm is at most the product of those of the wires, times the scalar norm to power $k$, by Cauchy–Binet. In terms of log absolute values of nonzero Smith entries in decreasing order, every top partial sum on the output is bounded by the sum of the corresponding top partial sums of the inputs with the scalar adjustment. Truncate each input list to output rank, which is no larger than any input rank. Weak majorization bounds the sum of exponentials by that of the coordinatewise sums. To see the majorization step directly, the sum of positive parts above each threshold is the maximum of top partial sums less that threshold times their length. Integrate against the second derivative of the exponential. Finally apply Hölder with weights $\ell_j/L$ to the sum of exponentials. This gives exactly the desired matrix bound. It also treats zero or rectangular site maps whenever the output is nonzero.

The infimum is unchanged by inserting trivial sites. Subdivide a wire by splitting its entry valuations in proportion to the new lengths. Rational approximations with the same total suffice, using algebraic roots. Conversely collapse the product at a trivial intermediate site by the matrix bound and integral Smith elimination. To remove an outer trivial site, absorb the resulting row or column into the next map after dividing by an entry of greatest norm. The resulting scalar costs no more than the removed wire. Extension at an outer end uses a one-dimensional unit wire. This also handles tensors supported at just one point.

The infimum equals the minimum in (3) of [line.md](line.md). The bound from above uses that file's §2. For the reverse direction take **any** wire representation of $T$, tensor it $n$ times, and add the auxiliary wires constructed in §6. Group parallel wires by tensor product, for which diagonal costs add. The resulting endpoint matrix must obey the preceding matrix bound. Therefore (9) holds with any proposed representation cost in place of $P(T)$, proving the reverse bound. In particular the value is finite and is independent of the number field containing the entries. Applying an integral local map decreases the infimum weakly by composition. The scalar rule is immediate by allowing the inverse scalar for the reverse bound.

**Products.** Put both tensors on the same ordered set. The upper bound follows by pairing wires. For the lower bound apply the endpoint constructions of §6 separately to both $n$th powers with the same $n$, then tensor the two outputs. Their matrix values add exactly by diagonal elimination. The achieved endpoint value minus auxiliary cost in each case is at least $n$ times its minimum minus $O(\log(n+1))$. Apply the matrix bound to any representation of the product and divide by $n$. This proves additivity.

**Direct sums.** For a finite family $T_i$ on a common set of width $L>0$, redistribute each summand's representation cost $c_i$ between its edges in proportion to the lengths. This can be done to arbitrary accuracy by multiplying the wires by scalars whose product is the overall scalar. The available log norms are dense. Take block direct sums of the wires and require the block choices to agree at every interior site. The resulting cost tends to $L\log\sum_i e^{c_i/L}$. For the reverse bound, the $n$th power of a direct sum restricts by integral maps to

$$
\Delta_S\!\left(\binom{n}{n_1,\ldots,n_b}\right)
    \otimes\bigotimes_i T_i^{\otimes n_i}
$$

for any chosen letter counts. Every site knows the word of block choices and can put its factors in the same canonical order. The shared label $\Delta_S(d)$ costs exactly $L\log d$ by a path of unit wires and projection to the two endpoints. Divide by $n$, approximate any probability list by types and maximize the resulting entropy plus weighted costs. The log-sum formula follows. At a single site this is the maximum. Zero summands may be discarded by coordinate projections and reinserted integrally.

## 2 · Geometric values and the simultaneous comparison

The positive-scale infima therefore obey all three functional rules of [Simultaneous adelic comparison, Definition 1.2][sa] on a line. As $\lambda$ tends down to zero they converge on integer arrays to (2) of [global.md](global.md) by (3) there. No geometric functional was used to bound those numerical minima. Rational arrays follow by clearing a scalar. The same holds for algebraic arrays by the number-field argument below. The limit preserves products and direct sums. A nonintegral restriction is a scalar times an integral restriction and the scalar charge tends to zero. Positive dilations scale (2) by the same factor by scaling its feasible weights. This gives a geometric functional and the uniqueness in [global.md](global.md) identifies it. Multiplying the scale by a positive constant is equivalent to dividing all lengths by that constant and multiplying the price by it. Continuity follows from the uniform sublevel compactness in §2 of the local proof on that interval, because $\theta$ is bounded away from zero.

## 3 · Number fields

For a fixed number field $K$ take a finite place $v\mid p$ with normalized integer valuation $\nu_v$, ramification index $e_v$ and $\theta_v=\lambda_v\log p/e_v$. At infinity take Euclidean or Hermitian norms, one per real place or complex pair. Weight all terms in the degree by $n_v=[K_v:\mathbb Q_{v_0}]/[K:\mathbb Q]$. Use natural units $\nu_v\log p/e_v$ on finite-place norms. If $T$ has entries in the ring of integers of $K$, the conclusion of [global.md](global.md) becomes

$$
0\le \sum_{v\in S}n_v\frac{H_*-P_{v,\lambda_v}(T)}{\lambda_v}
\le \min_j\sum_{v\mid\infty} n_v
          \sum_i q_{ji}^{\downarrow}\log\sigma_{ji,v}^{\downarrow}
\le \sum_{v\mid\infty} n_v\log\|T\|_{F,v}-\tfrac12\max_j h(q_j).
$$

For completeness the changes to the proof are as follows.

* Work with bases and subspaces over $K$ in (1) and (2) of that file. The unique extremizing zero pair for the geometric optimization descends to $K$ by invariance under all automorphisms of its algebraic closure over $K$. At each finite place the residue field is finite and the local proof is unchanged. The exterior norm proof uses integral bases of **local** suffix lattices only. A single global integral basis need not exist.
* The weighted product formula makes determinant degrees well defined. To see that the maximizing subspaces exist, bounded degree from below bounds the usual projective height of their Plücker coordinates from above, up to a constant from the fixed norms. In a projective chart each coordinate ratio has bounded height, since the absolute value of the denominator coordinate cancels in the global sum. Such elements of $K$ form a finite set. Indeed their denominator ideals have bounded norm and thus only finitely many possibilities, and within each associated fractional ideal the archimedean embeddings stay bounded. The fractional ideal is a lattice in the space of embeddings. All other steps of the threshold argument are comparisons of weighted degrees.
* At each infinite place take the same cut, using adjoints for complex metrics. The prefix and suffix norm argument gives the singular values at that embedding. The finite-place bounds and the flag ordering argument are unchanged. Outside the selected finite places the suffix lattices agree with standard local lattices almost everywhere.
* For an algebraic array clear one scalar to make its entries integral. At one selected place the comparison bounds $H_*-P_{v,\lambda}$ by a finite constant times $\lambda/n_v$. The limit is independent of all choices, since the value at positive scale was independent of the field and the geometric optimization is independent of the place. Thus one may evaluate these uniquely determined local values at any extension of a given place. At a fixed prime the usual local degree weights are compatible under enlarging the number field. This comparison uses no optimization over different geometric functionals.

The proof uses positive scales at the finite places. It does not assert existence of a canonical tensor functional in dimensions greater than one.

[sa]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf
