# Arbitrarily large real coefficients still require growing width

[Proof](exactproof.md) · [Lean and controls](exactchecks.md) · [Two arithmetic errors](short.md) · [Signed construction](walsh.md)

The count for a fixed choice of labels in [Eto v2, Remark C.16](https://hexagonmath.org/pdf/2612.04265v2#page=62) can drop exponentially after relabelling. Can unbounded coefficients keep the number of relabelled terms fixed? For exact equality on the sign example, the following theorem rules that out without **any** restriction on coefficient sizes or denominators. Each term can have different permutations on all four sites.

## 1 · A finite statement

Let $m\ge1$ and let $H_1,\ldots,H_m$ be any $N$ by $N$ sign matrices with mutually orthogonal rows **within each matrix**. Thus $H_s H_s^{\mathsf T}=N I$. Suppose there are real numbers $a_s(x),b_s(y)$, possibly zero, giving the identity

$$
 \sum_{s=1}^m H_s(x,y)\,a_s(x)b_s(y)=1\qquad\text{for all }x,y.
$$

Then

$$
 \boxed{N\le \left[m\,(2^{m+1})^m\,m!\right]^2.}
$$

The bound depends only on the number of terms. The [Lean theorem](lean/V88/ExactSign.lean) is `V88.ExactSupport.signs`. Its [four-site version](lean/V88/ExactWalsh.lean) uses the same local maps as in the earlier upper bound.

For $T_{-1}^{\otimes n}$ the equal-pair entries of a relabelled image have this form with $N=2^n$. If two permutations on a wire choose different inputs the multiplier at that letter is zero. Otherwise it is the product of those two scalings. Each $H_s$ is a row and column permutation of the Walsh table after the fixed bit exchange in [the construction](walsh.md). Therefore

$$
 n\le2m(m+1)+2\log_2(m\,m!).
$$

In particular $m\ge (1/\sqrt{2}-o(1))\sqrt n$ as $n$ tends to infinity. The bound is asymptotic and weak at small sizes. It is compatible with both polynomial and exponential growth.

## 2 · Mechanism

Instead of directly bounding the old weights, look at the list of sign patterns that would work at a single chosen entry of a column. Cramer's rule gives bounded new weights for that list. Other entries in the column need not use the same list. A product of linear factors **zeros out** every incompatible entry, using just $m$ variables. Squaring gives a nonnegative test matrix with positive diagonal.

The test matrix cannot concentrate its entire contribution on a few letters once we change the units of its rows and columns. Its small polynomial degree bounds how many separated terms it needs. These facts together let orthogonality detect the cost even when the original coefficients are arbitrarily large. Neither the new weights nor the test matrix are required to be admissible arithmetic maps.

## 3 · Boundary

The argument uses exact equality. With an additive error a factor at an unwanted entry can be tiny and still multiply arbitrarily large values of the other factors. A nonzero integer carry likewise need not vanish in the polynomial. The [other proof](short.md) handles those effects with a height assumption and a weaker exponent. Neither proof decides the subexponential comparison in Eto's definition. No claim for dense changes, unrestricted placements, or novelty.
