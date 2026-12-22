# V88 · From an AAC functional to an OpenAI Price

PRICE-088. The central result is [`V88.Format.price`](lean/V88/FieldPrice.lean), an actual term of the [OpenAI `Price` type][defs] constructed from an actual [AAC `Tensor.Functional`][func]. The value rule [`on_ring`](lean/V88/FieldPrice.lean) identifies its evaluations on all arrays over the original ring. See [joint replay](lean/README.md) for the environment. This concerns a direction of passage between definitions. It leaves questions of equality between independently chosen prices open.

## 1 · What is assumed?

* The site set $S$ is nonempty and can be infinite. No metric is required.
* The coefficient ring $A$ is a domain with the AAC `ValuedSeminormedRing` structure. Take a fraction field $K$ with a nonarchimedean absolute value $\alpha$ restricting to the given AAC absolute value on $A$. This implies the latter is faithful. No completeness or discreteness is assumed.
* Choose any AAC functional $F$ over $A$ on $S$. Its width at a finite site set $s$ is `F.ghzRate` of the inclusion $s\to S$. This is the logarithm to base two of the value of a two-label diagonal on that set. The laws only constrain widths of nonempty sets.

Then `price F α ha ultra` satisfies all fields of `Price (rate F) α`. In particular there is no assumption of a positive width on distinct sites. For a finite [OpenAI layout][layout] $L$ on $X$, take as partitions the equivalence relations of $L$. For $T:X\to K$ write $B=dT$ with $B$ over $A$ and $0\ne d\in A$. The constructed value is
$$
 \log\!\left(\frac{F(\operatorname{classOf}(L,B))}{\alpha(d)}\right)
$$
with $\log0=\bot$. All nonzero entries can be read by taking a product of local coordinate filters. Thus zero is the only input with bottom value. The convention also handles the empty format.

[`globalPrice`](lean/V88/RingPrice.lean) applies the theorem to any number field with $A$ its ring of integers, using the house seminorm and trivial absolute value. [`clear_value`](lean/V88/RingPrice.lean) checks that any nonzero denominator in the display may be used. To reach the `ColdPrice` type on the calibrated plane one must additionally identify the rate on all finite site sets with `Flat.width` and check homogeneity.

## 2 · Two points that could have gone wrong

**A matrix kernel may be small only after cancellation of scalar factors.** In [Kernel](lean/V88/Kernel.lean) the pure coefficient on an input-output pair can be $c\prod_i f_i$, with only the entire product bounded by one. Clear the scalar and all factors to ring elements. Compare the resulting product to the entire denominator, also as a locally known multiplier, by [the readable product theorem](visible.md). The input tensor is cleared separately. Their nonzero denominators cancel in the real inequality. The all-ones output format is free by [Legs](lean/V88/Legs.lean), using the gluing axiom of the layout. After multiplication, summing over the old input is exactly an AAC fibre sum. This proves monotonicity for the full pure kernels of `FlexPrice`.

**An upper bound for adding terms need not itself be the disjoint sum formula.** [Orders](lean/V88/Orders.lean) and [Tag](lean/V88/Tag.lean) use the [AAC method of types][types] and its [direct sum proof for plane layouts][direct] on an arbitrary finite family of slots. Give every slot the index of the summand. In a power of this array the words with fixed counts give copies of a common product. Their number supplies the diagonal factor. Selecting the type, and conversely summing over polynomially many types, gives the two inequalities. For positive width $w$ the $1/w$ power of the nonnegative value adds. For zero width one gets the maximum, including the empty sum convention after taking logs. There are no power roots at zero width.

[Untag](lean/V88/Untag.lean) shows that in an OpenAI block family, each sample belongs to at most one nonzero block and each slot in $s$ already distinguishes that block on nonzero samples. Thus one may add and remove the tag. Nonzero blocks may be interspersed with zero blocks. [FieldPrice](lean/V88/FieldPrice.lean) clears the whole family with one denominator, applies the sum rule and cancels the common shift using the OpenAI `soft` formula. Width zero and zero tensors are included.

## 3 · Boundary and next checks

This comparison is stronger than matching one numerical example. It proves preservation of the specified operations on **every finite format**. The domain assumptions matter. In particular an arbitrary auxiliary AAC coefficient ring with a kernel in its absolute value is outside this statement. The reverse asymptotic comparison at finite places in [finite.md](finite.md) requires further work and is not implied by this theorem.

[defs]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/Defs.lean#L32-L80
[layout]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/Tensor/Layout.lean#L31-L44
[func]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L95-L118
[types]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Sums.lean#L51-L90
[direct]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/Sums.lean#L84-L154
