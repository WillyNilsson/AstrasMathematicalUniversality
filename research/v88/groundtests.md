# V88 · What the checked AAC Liouville definition requires

**Status.** The two equivalences below are in Lean at the [V87 pins](../v87/sources.md), including the scalar calculation over number fields. [The arithmetic comparison](bidirectional.md) uses them in a further hand argument. Here “AAC” refers to the [Sernau–Claude source for `ObeysLiouville`][aac], with its house mass and its coefficient rings. This version should be distinguished from [Eto's reading of the earlier development](comparison.md).

## 1 · Test on the ground ring

Let $K$ be a number field of degree $d$, $O=\mathcal O_K$ and $F$ **any** AAC `GeodesicFunctional` on $O$. Take the given coordinates. No calibration, homogeneity or minimality is required. For a tensor class $T$ of positive $F$-value put $H=\log F(T)$. Let the sum of the houses of its sample weights be at most $e^h$. This mass belongs to the given presentation.

For a nonzero prime ideal $\mathfrak p$ put $b_{\mathfrak p}=\log\#(O/\mathfrak p)/d$. Take a finite set $S$ of **distinct** prime ideals and arbitrary rates $t_{\mathfrak p}>0$. Take the valued point $v_{\mathfrak p}$ on $O$ whose value on $z\ne0$ is
$$
 \alpha_{\mathfrak p}(z)=\exp(-t_{\mathfrak p}\operatorname{ord}_{\mathfrak p} z).
$$
The usual AAC construction of the ring of real powers $\Omega_{\mathfrak p}=O[\mathbb R]$ and its Gauss valuation is still used. No other base algebra has to be tested.

[**Places.iff_primes**](lean/V88/PrimeTests.lean) proves that $F$ obeys the full AAC Liouville condition if and only if
$$
 \boxed{\quad\sum_{\mathfrak p\in S} b_{\mathfrak p}\,
       \frac{H-u_{\mathfrak p}}{t_{\mathfrak p}}\le h\quad}
\tag{1}
$$
for every choice above whenever the local bound $u_{\mathfrak p}$ on $T$ is [implied][implied] by the global bounds of $F$. This means the actual AAC asymptotic relation after mapping the bounds by constants. The empty set is included.

[**Places.iff_unpinned**](lean/V88/Unpinned.lean) proves the same equivalence with a different antecedent in (1). Require $G(T)\le\exp u_{\mathfrak p}$ for **all** AAC functionals $G$ over $\Omega_{\mathfrak p}$ whose log bounds include the global bounds of $F$ on constants. Here and below $T$ in $G$ denotes the constant image. There is **no** demand for equality on wires in this test. These are the functionals defined in [the tensor source][functional], without the extra conditions on `F.LocalFunctional`. In particular, if this second test is described with a supremum, the supremum is taken separately at each coordinate.

## 2 · Why arbitrary auxiliary algebras and repetitions drop out

Consider any instance of [`WeightedValuedPoints`][weighted]. It consists of a finite family $v_i$ on one $O$-algebra, weights $w_i$ summing to one and a mass coefficient $M$. Its scalar clause is
$$
 0\le \sum_i w_i y_i+M h
 \quad\text{if}\quad 0\ne z\in O,\quad
 v_i(z)\le e^{y_i},\quad \|z\|_{\rm house}\le e^h .
\tag{2}
$$
In $v_i(z)$ the image of $z$ in the auxiliary algebra is understood. Apply (2) to 1 with a single upper bound increased. All weights and $M$ are nonnegative. At any positive-weight point the restricted valuation is faithful, since otherwise the upper bound on the log of a zero value could tend to $-\infty$ with all others held at zero.

[Center](lean/V88/Center.lean) proves each faithful restriction is trivial or has the form in §1. The ideal of elements of value below one is the center. For the nontrivial case, elements having the same order have equal value. Write their ratio with a denominator outside the center by localization. Its numerator is outside too. Apply this to powers of an integral uniformizer. The ambient valuation may have a kernel outside $O$.

[LocalBounds](lean/V88/LocalBounds.lean) proves that the set of locally implied bounds on constants at a positive-weight point is exactly the same for its restricted valued point on $O$. Use [Change.relation](lean/V88/Change.lean) twice with the zero seminorm on the common ground ring and the restricted valuation there. This uses faithfulness **only on that ground ring**. The trivial case adds no constraint. The scalar condition with $M=0$ holds at that point alone, and [the AAC product argument][scalar] gives the global relation with exponent zero, hence the bound by $F$. This is [trivial_bound](lean/V88/PrimeTests.lean).

The sharp inequality at a given prime is
$$
 \boxed{\qquad\sum_{i:\mathfrak p_i=\mathfrak p} w_i t_i\le M b_{\mathfrak p}.\qquad}
\tag{3}
$$
The sum includes only positive-weight nontrivial restrictions. For every integer $m\ge1$ put $R=\lfloor\exp(m b_{\mathfrak p})\rfloor$. There are $(R+1)^d>\#(O/\mathfrak p^m)$ elements in the box of coefficients $0,\ldots,R$ of an integral basis. Two have the same residue. Their difference $z$ is nonzero, of order at least $m$ and house at most $\exp(C+m b_{\mathfrak p})$ for one constant $C$ depending only on the chosen basis. [SmallIdeal](lean/V88/SmallIdeal.lean) proves the box argument. Set $y_i=-m t_i$ on the selected fiber and zero elsewhere. [Charges.cap](lean/V88/Charges.lean) deduces (3) from (2) for unbounded $m$. No principal-ideal assumption or choice of a unit is needed.

Now discard nonpositive contributions to the weighted loss $\sum_i w_i(H-u_i)$. For every remaining prime choose one of the indices maximizing $(H-u_i)/t_i$ above that prime. By (3) and (1) the sum is at most $M h$. [Distinct.aggregate](lean/V88/Distinct.lean) proves this including empty cases. Restoring the sum of weights gives the original weighted AAC inequality.

## 3 · Why these tests are necessary

For a nonempty $S$, write $D=\sum_{S} b_{\mathfrak p}/t_{\mathfrak p}$. Give the chosen points the weights $b_{\mathfrak p}/(D t_{\mathfrak p})$ and $M=1/D$. The scalar product formula on $O$ proves (2), using the nonnegative orders outside $S$ and the largest conjugate at infinity. See [PrimeFamily](lean/V88/PrimeFamily.lean). Multiplication by $D$ gives (1). The empty case follows from one trivial valued point with $M=1$. [Liouville](lean/V88/Liouville.lean) proves both directions with the trivial test still present.

Finally the [AAC duality theorem][dual] applies to the monoid of constant bounds since it implies finite bounds for every tensor by [the wire argument][exists]. An implied bound controls every $G$ from §1. Conversely an upper bound on every such $G$ implies the local bound after any positive slack. Use $u_{\mathfrak p}+\epsilon t_{\mathfrak p}$ and let $\epsilon$ decrease on the fixed finite set. This is the last step of [Unpinned](lean/V88/Unpinned.lean). It does not impose equality on any wire.

[aac]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/Main.lean#L57-L95
[weighted]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/ValuedPoints/AdelicLogBounds.lean#L36-L72
[scalar]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/ValuedPoints/AdelicLogBounds.lean#L175-L213
[implied]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Geodesic/ValuedPoints/BaseChange.lean#L51-L66
[functional]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L94-L117
[dual]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Duality.lean#L238-L245
[exists]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/ProductFormula/LocalFunctional.lean#L60-L66
