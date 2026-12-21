# V87 · When do the individual readings suffice?

CUTS-087. Hand proof using [the general mixture bound](mixture.md). The criterion below needs just **one** full-support test. A separate [group example](polygon.md) uses published results to evaluate a case outside the criterion.

**Strengthening.** [The finite translation proof, (7)](finite.md) gives $\Phi(\mu)\ge\sum_C w_C H_\mu(F_C)$, strengthening (3) below from a nested family to *all* positive cuts. It yields the same necessity in the criterion. It does not imply the analogous mutual information inequality for general hidden $Z$ by taking a difference of two lower bounds.

## 1 · What is meant by a cut?

At the origin keep the complete label $X$ in a nonempty finite set. Every other site $j$ holds a deterministic report $F_j(X)$ in the standard basis. The coefficient of each label is initially one. Let $\Phi(\mu)$ be the limiting price of a fixed type with distribution $\mu$ as in [mixture.md](mixture.md). The price at a point mass is zero. No linearity, group law or independence is assumed on the reports.

Use the positive cut weights $w_C$ of [polygon.md, §2](polygon.md). A cut is the set of sites on the opposite side of a straight line from the origin. We ignore sets of zero weight. For every set $A$ of reporting sites,
$$
W(\{o\}\cup A)=\sum_{C:C\cap A\ne\emptyset} w_C .
$$
Thus the lower bound (2) of [mixture.md](mixture.md) is exactly
$$
J_\Phi(Z;X)\ge \sum_C w_C\max_{j\in C} I(Z;F_j). \tag{1}
$$
This follows by integrating the indicator that at least one member of $C$ exceeds a threshold. Taking $Z=X$ gives $\Phi(\mu)\ge L(\mu)$, where
$$
L(\mu)=\sum_C w_C\max_{j\in C} H_\mu(F_j).
$$

**Criterion.** The following are equivalent.

1. In every positive cut $C$ there is some $j(C)\in C$ whose report determines all other reports in $C$ on the whole label set.
2. Equality holds in (1) for every finite joint law of $Z,X$.
3. For one law $\mu$ assigning positive mass to every label, $\Phi(\mu)=L(\mu)$.

Whenever they hold, for arbitrary nonzero coefficients $a_i$ we have
$$
\boxed{P(T(a))=\max_\mu\left\{\sum_C w_C H_\mu(F_{j(C)})
                          +\sum_i\mu_i P(a_i)\right\}.} \tag{2}
$$
This is an actual price formula at the given coefficient valuation. Neither the order of the sites nor a uniform law has to maximize (2). The single test in 3 concerns a fixed empirical law in the limit. The price optimized over laws is a different datum.

## 2 · Sufficiency by copying in order

Assume 1. Place the sites in a linear extension of the refinement order, with finer reports first and ties arbitrary. When processing $j$, let $A_j$ consist of the origin and all earlier sites whose reports determine $F_j$. For any positive cut containing $j$ and an earlier site, at least one earlier site in that cut belongs to $A_j$. Indeed the finest report of the cut is either earlier than $j$ or equivalent to $F_j$. If the finest is equivalent to $F_j$, any earlier member of this cut must also be equivalent, since a strictly coarser one would come later.

Start from the vector of all words in a fixed type at the origin. It has price zero by integral projection onto one word and the reverse local map. Send the string of report $j$ using the [ordinary tap bound][tap] from $A_j$ to $j$. All supplying sites can compute it locally. Keep their earlier records, and erase any extra copies at the supplying sites after this step. The log alphabet size is at most $nH_\mu(F_j)$ by the multinomial bound. Hence the price per letter used at this step is at most
$$
\big(W(A_j\cup\{j\})-W(A_j)\big)H_\mu(F_j).
$$
A cut contributes precisely when $j$ is its first processed site. That site is a finest report of the cut. Summing and taking limits gives $\Phi(\mu)\le \sum_C w_C H_\mu(F_{j(C)})=L(\mu)$. The reverse inequality is (1). Extend to real laws by continuity. Applying the formula to a law and its conditional laws gives 2 since data processing makes $j(C)$ a maximizer of the mutual informations in that cut. The variational formula for $\Phi$ gives (2). Implication 2 to 3 follows by taking $Z=X$ uniform.

## 3 · Necessity with a quantitative witness

For **any** order of disclosures of the reports, apply (1) conditionally at every step. First reveal one report, then the next, and finish by revealing $X$ itself. At a given cut, the sum of the mean conditional maxima is at least the sum for any one fixed member of the cut, which telescopes to that member's entropy by the chain rule. Furthermore, whenever the members of a cut $C$ come first in this order, the contribution of that cut is at least $w_C H(F_C)$, where $F_C$ is their joint tuple. In those initial steps the report being disclosed is itself among the choices in the maximum. Its conditional mutual information with itself is its conditional entropy.

Take any family $\mathcal C$ of positive cuts nested by inclusion. One order has all of them as prefixes. Since conditional gaps for $\Phi$ telescope and point masses have zero price, we get
$$
\boxed{\displaystyle
\Phi(\mu)-L(\mu)\ge
\max_{\mathcal C\ \mathrm{nested}}\,
\sum_{C\in\mathcal C} w_C
       \big(H_\mu(F_C)-\max_{j\in C} H_\mu(F_j)\big).}
\tag{3}
$$
If 1 fails, take the offending cut alone. At full support, every one of its members leaves positive conditional entropy in the tuple. The right side is strictly positive, contradicting 3. This also explains why checking a law supported on only some labels could miss the obstruction.

The argument in (3) is about $Z=X$. For a general hidden choice it would be unjustified simply to disclose the reports at no cost in place of disclosing $Z$.

## 4 · Two sites away from the origin

Let $F,G$ sit at distances $a,b$ from the origin and at distance $c$ from each other. Put $\alpha=(a+b-c)/2$. The three potential cut weights for $F$ alone, $G$ alone and the pair are $a-\alpha,b-\alpha,\alpha$. With $U$ any common report determined separately by each of $F,G$,
$$
\boxed{\displaystyle
aH(F)+bH(G)-\alpha I(F;G)\ \le\ \Phi(\mu)\
\le aH(F)+bH(G)-\alpha H(U).} \tag{4}
$$
For the lower bound apply (3) to the cut containing both sites if it has positive weight. For the upper bound send the word of $U$ to both at price per letter at most $(a+b-\alpha)H(U)$. For each given word of $U$ there are at most $\exp(nH(F\mid U))$ possible words of $F$ of the prescribed joint type. The count is a product of multinomials inside the blocks of equal $U$. Use the same alphabet of indices for every word of $U$ and send the relevant index from the origin to the site of $F$. Decode there using the word of $U$. Do the same for $G$. The center can retain the complete word throughout. Summing the three prices gives the upper bound.

In particular, when $\alpha>0$ the observable quantity
$$
K=\frac{aH(F)+bH(G)-\Phi(\mu)}{\alpha}
$$
lies between $H(U)$ and $I(F;G)$. The [two independently chosen geometric scores](bridge.md) also lie in this interval on admissible uniform presentations, by their inequality (3). All three coincide if $F,G$ are independent conditional on $U$. They can differ by at most $I(F;G)-H(U)$ in general. The sharper one-eighth bound for the two geometric scores has **not** been proved for $K$. At $\alpha=0$ the formula gives equality directly without dividing.

The case of independent fair bits shows (1) can be strict. Take $Z=X=(F,G)$ and a nondegenerate triangle. The actual type price in (4) is $(a+b)\log 2$, exceeding $L(\mu)$ by $\alpha\log 2$. At the other extreme a duplicate report at both sites gives equality with the individual bound.

**A genuinely planar exact example.** Put incomparable reports $F,G$ at two noncollinear vectors $u,v$ and the tuple $(F,G)$ at $(u+v)/2$. A cut containing both endpoints necessarily contains their midpoint. Every cut therefore has a finest report. The joint record at an intermediate site makes (2) applicable, even though neither endpoint determines the other. The crossing test is about what can be recovered in each geometric cut.

[tap]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf#page=25
