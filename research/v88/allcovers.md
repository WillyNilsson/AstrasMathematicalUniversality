# V88 · One fixed array detects the entire marked-line bound

[Coordinate definitions](contacts.md) · [Change of variables](changes.md) · [Recovering individual masses](readmarks.md) · [Proof status](coverchecks.md)

**Hand theorem.** Given the one-mark restrictions on an arithmetic profile, the missing inequality on the **sum over every mark** can be tested using one binary array, read as three four-by-four matrices after rational changes of variable. In fact the largest scaled discrepancy of the test equals the signed excess of the total mass above two. This includes negative excess. The statement about profiles is algebraic and does not assume abc. Applying it to bound the excess of every actual sequence still needs arithmetic input.

## 1 · What is read?

For $P=(x:y)$ set $a=x,\ b=y-x,\ c=y$. The variable is now $t=a/c$. Write
$$
 A=\{0,1,\infty\},\qquad B=\{2,-1,1/2\},\qquad
 \tau=\frac{\log(4/3)}{\log 4},\qquad \kappa=1+3\tau.
$$
Assume $P$ avoids these six marks. Use the same [binary array and three regroupings](fourtest.md). At each finite place use local primitive coordinates and reduce the matrices to the residue field. Denote the ranks by $R_{J,v}$. Put
$$
 r(P)=\sum_{v\ {\rm finite}} b_v\sum_{J=1}^3
              \frac{\log(4/R_{J,v})}{\log4},\qquad
 h_3(P)=\frac14\sum_{v\ {\rm finite}}
          (3e_{\infty,v}(P)+e_{1/2,v}(P)).
$$
The equations of these last two points are $Y$ and $Y-2X$. The determinant of the third matrix is $c^3(b-a)=y^3(y-2x)$. Thus $h_3$ uses the finite orders of that determinant in primitive local coordinates. For coprime rational integers this is exactly the earlier $\tfrac14\log|\det|$. The local convention works for a nonprincipal coordinate ideal.

[Lean checks](lean/V88/CoverRank.lean) over any field that in each of the three cuts the rank is one when the first factor below vanishes, three when only the second vanishes, and four otherwise.
$$
 (a,a+2b),\qquad (b,2a+b),\qquad (c,b-a).
$$
The only simultaneous hits within a pair are above 2, costing a bounded correction in the truncated sum. For each fixed map $f$ of degree $D>0$, divide $r(f(P))$ and $h_3(f(P))$ by $h(f(P))$. The respective limits, in terms of the transformed profile (5), are
$$
 \rho_f=3+3\tau-\delta'_A-\tau\delta'_B,\qquad
 H_f=1-\theta_f,\qquad
 \theta_f=\frac14\sum_{v\mid\infty}
       (3\alpha'_{\infty,v}+\alpha'_{1/2,v}).
 \tag{8}
$$
Subscripts denoting sets mean sums. These identities follow from the ranks and the product formula. We can also **define** the two readings for abstract data by (8) and (5).

## 2 · An exact identity, including its sign

Consider nonnegative deficits with the individual degree caps and any local positions and speeds satisfying (1) **except possibly** $\sum_i\delta_i\le2$. Let $M=\sum_i\delta_i$, possibly infinite. Then
$$
 \boxed{\quad
 \sup_{f\in\mathbb Q(t)\setminus\mathbb Q}
 D\big(\kappa H_f-\rho_f\big)=M-2 .
 \quad}
 \tag{9}
$$
One obtains the same identity allowing all $f\in K(t)\setminus K$. Maps over $\mathbb Q$ suffice even if the original points are over $K$.

**Upper bound.** Let $U=f^{-1}(A)$ and $V=f^{-1}(B)$ denote finite sets of closed points, and let $r_U,r_V$ be total geometric ramification on those sets. By (5) and (8) the quantity inside the supremum is
$$
 \delta_U+r_U+\tau(\delta_V+r_V)-2D-D\kappa\theta_f.
 \tag{10}
$$
Since $U,V$ are disjoint, $0<\tau<1$, $\theta_f\ge0$ and $r_U+r_V\le2D-2$, this is at most $\delta_{U\cup V}-2$.

**Reverse bound.** Fix any finite set $I$ of closed points. Enlarge it to include the closed point of every archimedean limit $z_v$ algebraic over $K$. There are finitely many places of this kind. Use the [explicit Belyi reduction](contactupper.md) to choose $g$ over $\mathbb Q$ with all these points over $A$ and all branch values in $A$. Postcompose $g$ by
$$
 L(u)=\left(\frac{u^2-1}{u^2+1}\right)^2 .
$$
This carries $A$ into $\{0,1\}$. Its only branch values are in $A$, since the numerator, denominator and their difference are squares and give six points of local degree two, including infinity. Equivalently differentiate in an affine chart and check infinity. Thus $f=L\circ g$ still has all branch values in $A$, so $r_U=2D-2$ and $I\subseteq U$. At any algebraic archimedean limit the image avoids both $\infty$ and $1/2$. A transcendental limit cannot map to either algebraic value under a nonconstant rational map over $\mathbb Q$. Hence $\theta_f=0$. Expression (10) is at least $\delta_I-2$. Taking the supremum over finite $I$ proves (9), without an interchange of an asymptotic limit and a supremum.

**Interpretation.** Given the individual restrictions, passing $\kappa H_f\le\rho_f$ for every rational substitution is equivalent to being in the complete list (1). Under fixed-field abc the [lattice and completion argument](contactfull.md) realizes every such candidate by a single sequence. Thus these tests decide the sole remaining global constraint on this particular family of data. They do not decide existence of a full tensor price with arbitrary prescribed values.

## 3 · Returning to finite arithmetic estimates

For **each fixed number field** the following statements are equivalent.

* The ordinary three-point abc estimate (4) of [the upper-bound note](contactupper.md).
* For every $q>1/\kappa$ there exists $C_{K,q}$ such that $h_3(P)\le q r(P)+C_{K,q}$ for all $P\in\mathbb P^1(K)$ off the six marks.

Indeed, (4) bounds $M$ by two on every limiting profile, giving $\kappa H_{\rm id}\le\rho_{\rm id}$ by (9). Also $\rho_{\rm id}\ge 1+3\tau=\kappa$ by (8), using the mass bound and $\tau<1$. If the estimate failed for any larger $q$, there would be a sequence with unbounded positive discrepancy, hence unbounded height since $h_3\le h+O(1)$ and $r\ge0$. Pass to a profile subsequence. It would have $H_{\rm id}\ge q\rho_{\rm id}$, a contradiction.

Conversely, apply the estimates to each fixed $f(P)$ along any profile sequence, omitting finitely many terms. First divide by its own height and take limits, then let $q$ decrease to $1/\kappa$. This gives $\kappa H_f\le\rho_f$ for each $f$, so (9) yields $M\le2$. The [three-point converse](contactupper.md) now gives (4).

The coefficient $1/\kappa$ itself fails as a finite estimate over every number field. Use the [rational boundary obstruction](fourproof.md) on rational points. Extension of the field keeps $h_3$ unchanged there, and $r$ cannot increase. Ranks of the rational reductions are unchanged under residue-field extension, and the sum of the truncated weights over a rational prime is at most the rational weight. The same applies to smaller positive coefficients. Equation (9) concerns **normalized limits**, where the boundary comparison does hold if (4) holds. This distinction is essential.
