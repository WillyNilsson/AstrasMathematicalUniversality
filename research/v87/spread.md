# V87 · A common limiting value for arbitrary centered records

SPREAD-087 and LIMIT-087. **Hand proof for independent review.** It uses the two published constructions in [translation.md](translation.md), the projection-order argument of [Arithmetic tensor geometry, Appendix A][atg], and finite coding. The local coding lemma is checked in [Spread.lean](lean/V87/Spread.lean). The tensor limits are outside the Lean claim.

**Update within V87.** The [finite construction](finite.md) proves the same fixed-type result with equality already at finite separation and gives a stronger error estimate for free optimization. It does not need the generic rotations of this earlier proof. We retain this alternative argument and its coding lemma. Its estimates are valid but can be loose.

## 1 · What is shared?

At the origin keep the complete label $i$ from a nonempty finite set $I$ of size $m$. At finitely many outer sites $x_j$ in the plane keep arbitrary deterministic reports $f_j(i)$. Denote the unit-coefficient centered tensor by $T$. Group observations at coincident sites. For a law $\mu$ on the labels, define
$$
G_V(x,\mu)=\sum_C w_C H_\mu(f_C),\qquad f_C=(f_j)_{j\in C}.
\tag{1}
$$
Here $C$ ranges over the nonempty sets of sites on the opposite side of a straight cut from the origin. Its weight is specified by the shared-label price $V$ as in [latin.md, §1](latin.md). Thus $G_V$ uses **joint** reports across each cut. It is defined from a finite table of ordinary Shannon entropies even for an irregular family of reports. Use $W$ for the Euclidean $V$ and $u$ for the uniform law.

**The experiment.** Let $Z$ be twice the Minkowski sum of the segments $[-d,d]$ for all nonzero pairwise differences $d$ between sites, including differences from the origin and taking each pair once. Write $B$ for its vertices. For $t\ge0$, place copies of **every** record, including the complete label, at all sites $x_j+tv$, $v\in B$, with $x_0=0$ and $f_0(i)=i$. There is still just **one** index $i$ in the sum defining $T_t$. In particular $T_0$ is reversibly equivalent to $T$. We may ignore the trivial case of no outer sites, when $Z=\{0\}$ and all unit prices are zero.

**Claim.** Use the OpenAI geometric or finite-place comparison price $P$, and one AAC homogeneous geodesic functional $F$ over the integers of a number field as in [translation.md](translation.md). There is a finite calibration $(b_k,R_k)$ as in that note, with the extra genericity in §5 below. It depends only on the locations and the norm. Then
$$
\boxed{\begin{aligned}
\lim_{t\to\infty}\big[P(T_t)-tW(Z)\log m\big]
  &=G_W(x,u)\\
  &=\lim_{t\to\infty}\left[\sum_k b_k P_F(R_k T_t)-tW(Z)\log m\right]\\
  &=\sum_C w_C\,\beta_Q(\mathcal I(f_C),\mathcal I(f_C)).
\end{aligned}} \tag{2}
$$
The last line uses Euclidean cut weights and any uniformly presented source in the arithmetic information model, at **one arbitrary finite prime** $Q$. It follows from [the checked diagonal comparison](sampling.md). The tensor prime and the reading prime can be chosen independently. The coefficient of $t$ is simply the cost of making the complete label available at $tB$.

There is no quasigroup, uniform fibre or nesting requirement here. On the [reversible tables](latin.md), the left side after subtraction is already constant. The existence of the limit for general records still leaves a genuine question about the price **before** the copies are added. We obtain a nonnegative difference and an exact test for its vanishing.

## 2 · Keep the law fixed first

Use either geometric system in its own norm and put $V=V_F$ or $W$. Write $\Phi_t(\mu)$ for the limiting fixed-type price of $T_t$ as in [mixture.md, §2](mixture.md). At $t>0$ choose any one of the complete copies to select a type. The result is independent of this choice because selection concerns exactly the words of complete labels. The product, permutation, sum and tap rules used for these prices are listed in [translation.md, §2](translation.md).

For the moment suppose that tied projections of distinct original sites have zero measure for the even representing measure $\sigma$ of $V$. This holds in the Euclidean case, including for collinear records. The desired fixed-law statement is
$$
R_t(\mu)=\Phi_t(\mu)-tV(Z)H(\mu)
\quad\text{is nonincreasing in }t,\qquad
\lim_{t\to\infty}R_t(\mu)=G_V(x,\mu).
\tag{3}
$$
Convergence is uniform in $\mu$.

To see monotonicity take a fixed word type of length $n$ and cardinality $M$. The placement of its copies at $t+s$ is the sum of the placement at $t$ and the displacement list $sv$, $v\in B$, for every original site. On this latter list the tensor is equivalent to a shared index on $sB$ with $M$ values. Indeed each vertex has the entire label word. Joint convexity and homogeneity for the fixed array give subadditivity in placements. Thus the price grows by at most $sV(Z)\log M$. Divide by $n$ and pass to the limit. The calculation uses homogeneity for geometric prices only. The finite-place consequence in (2) will follow by comparison in §5.

## 3 · Why no special algebra is needed in the limit

For a fixed rational law and a compatible word length $n$ let $D$ be its type class, $M=|D|$. Each projection onto any tuple of reports has as its image the entire corresponding projected type class. The symmetric group acting on word positions acts transitively on that class. In any fixed order of the sites, write $M_j$ for the number of observable prefix words through step $j$ in that order. Each feasible prefix just before step $j$ has exactly $r_j=M_j/M_{\rm prev}$ extensions. The initial count is one. Include the complete label in the order. The final count is $M$.

A next symbol can be an entire string of length $n$. An encoder at its site sees **only that string**. It need not know which prefix the receiver has. The [six-pair example](latin.md) shows why a perfect one-step encoder of $r_j$ values need not exist.

We need one order per vertex, as in §4. Let $L$ be the total number of (vertex, step) pairs, independent of $n,t$. In each step encode the symbol in $2Lr_j$ bins. For any one word there are at most $r_j-1$ competing symbols compatible with its prefix, each distinct from the intended symbol. With independent uniform bins the expected count of collisions in that step is at most $1/(2L)$ for this word. Summing over the steps, the expected fraction of words with any error is at most $1/2$. Consequently fixed local encoders allow exact successive decoding at **all** vertices on at least half the words. Decoding uses the unique compatible symbol in the bin. On unused inputs the local maps can be defined arbitrarily.

This works on any subset of the input words using the original competitor lists. Repeat on the uncovered half. Fewer than $2^k$ words require at most $k$ lists of local encoders. Thus $O(1+\log M)$ disjoint pieces suffice and each piece has encoders correct on it for all orders. [`V87.Spread.half` and `cover`](lean/V87/Spread.lean) prove the finite statements, allowing different alphabets and competitor sets. The Lean proof chooses each encoder by minimizing the number of affected words and uses the union bound.

The extra log alphabet cost per digit is $\log(2L)$, which vanishes after division by $n$. The extra price of adding the disjoint pieces back by direct sum and local folding is at most the width of the **fixed** output placement times $\log O(1+\log M)$. This too is $o(n)$ for fixed $t$. We must take $n$ to infinity before taking $t$ to infinity. The argument does not assert an efficient construction for huge alphabets.

## 4 · The directional bounds

The chamber of directions exposing vertex $v$ of $Z$ orders the projections $u_j=g\cdot x_j$ from largest to smallest. Put
$$
a_{vj}=H_\mu(f_j\mid\text{preceding reports in that order}).
$$
Thus $\log r_j/n\to a_{vj}$ by multinomial counts. Their sum at each vertex is $H(\mu)$. The complete report at zero makes all later increments zero. On the chamber the integral over positive thresholds of the entropy of the joint far-side tuple is $\sum_j a_{vj}u_j$. Its integral over all directions equals (1).

For a symbol available at $p+tB$ the incremental width to make it available at $(t+1)v+Q'$ is
$$
D_{v,t}(p,Q')=\int [-t(h_Z(g)-g\cdot v)+g\cdot(v-p)+h_{Q'}(g)]_+\,d\sigma(g).
$$
This is the support function calculation in [latin.md, §4](latin.md). Here $Q'$ is a finite set of locations. The tap bound multiplies the width increase by log alphabet size.

**Gathering.** Restrict at the complete record to the good half of a type. From the original records at $x_j+tB$ send the compressed digit of each vertex order to $(t+1)v$. The receivers can recover the full word. This gives a common label on $(t+1)B$ with at least $M/2$ values. Thus, after the type limit,
$$
\Phi_t(\mu)\ge(t+1)V(Z)H(\mu)-\sum_{v,j}a_{vj}D_{v,t}(x_j,\{0\}).
\tag{4}
$$
**Distribution.** For each of the disjoint good pieces start with a complete common label for its words on $tB$, using at most $M$ values. Send the digit of step $j$ to $(t+1)v+Q_{vj}$, where $Q_{vj}$ consists of $x_j$ and all later sites in this order. Every receiver obtains its prefix and can decode its own report. The resulting pieces can be summed as in §3. Hence
$$
\Phi_{t+1}(\mu)\le tV(Z)H(\mu)+\sum_{v,j}a_{vj}D_{v,t}(0,Q_{vj}).
\tag{5}
$$
These inequalities extend to all real laws by continuity for fixed $t$. Inside the chamber of $v$ the two integrands reduce to $h_Z(g)-u_j$ and $h_Z(g)+u_j$ respectively. The choice of $Z$ ensures $h_Z(g)\ge\max_j |u_j|$. Off its closed chamber either integrand tends to zero and is uniformly bounded. The boundaries have measure zero by the genericity assumption. Summing, subtracting the shared cost and applying dominated convergence squeezes the limit in (3). The contribution of the parts outside the chambers is uniformly bounded in $\mu$, since $\sum_j a_{vj}=H(\mu)\le\log m$ and there are finitely many vertices.

In particular for **all** centered records,
$$
\Phi_0(\mu)\ge G_V(x,\mu).
\tag{6}
$$
For an AAC norm with mass on tied directions, (6) at the initial placement still follows by perturbing the finitely many sites to avoid the countably many atoms and using continuity. Moving a report to a new point costs at most the length of the motion times the log alphabet size by a wire. The bound is uniform per letter on types. This does not claim (3) for an unperturbed zonotope with such ties.

## 5 · From types to prices in both releases

**Finite places.** For every individual type of a centered unit tensor the reduction still has the same list of basis entries with the same central index. By [ERH, Theorem 4.2 and Lemma 4.3][erh], the comparison price of this integral type lies between the geometric price of its reduction and the geometric price in characteristic zero. The same holds for the limits defining $\Phi_t$. Both geometric endpoints obey (3) with the same Euclidean cut weights. Thus the finite-place limit and (6) follow, uniformly over comparison places and scales. This argument does not require the arithmetic functional to be homogeneous. Coefficients that are not units will be accounted for separately.

**Removing the type restriction.** The variational identity of [mixture.md, (1)](mixture.md) gives
$$
P(T_t)-tV(Z)\log m=\max_\mu\{R_t(\mu)-tV(Z)(\log m-H(\mu))\}.
\tag{7}
$$
The second term forces the optimizing laws to tend to $u$ since $R_t$ is uniformly bounded and the entropy has a unique maximum. Testing at $u$ and using uniform convergence in (3) prove that (7) tends to $G_V(x,u)$. If a nonzero coefficient $a_i$ multiplies the $i$th complete summand **once**, replace $R_t(\mu)$ in (7) by $R_t(\mu)+\sum_i\mu_i c_i$ with $c_i=P(a_i)$. For fixed coefficient prices the limiting answer increases by $m^{-1}\sum_i c_i$. This last argument uses the type formula on the OpenAI side. In particular at a finite place this is the mean of the scaled log absolute values. We never apply the reduction comparison to an array after nonunit coefficients have been inserted.

**The rotations.** For the AAC norm avoid all rotations for which an atom of $\sigma$ is perpendicular to a rotated nonzero difference vector. This removes at most countably many angles. We can still realize the exact finite calibration of [translation.md, §4](translation.md). Indeed the mean of the continuous vector of wire lengths belongs to the relative interior of its convex hull. Otherwise a supporting functional through the mean, nonconstant on the hull, would have a nonnegative difference from its mean everywhere and a strictly positive difference on an open set. Its integral could not be zero. The convex hull of the good rotations is dense in the full convex hull and contains its relative interior. To see the latter, take a small simplex about an interior point in the affine span, approximate its vertices by points of the dense convex hull and keep the point strictly inside. Dimension zero is immediate. Carathéodory now gives the same bound on the number of terms.

All segment directions of $Z$ are pairwise differences of the original sites. Minkowski additivity and the wire calibration therefore give $\sum_k b_k V_F(R_k Z)=W(Z)$. By (3) and inclusion-exclusion for the cut weights, the sum of the AAC limits with coefficients $b_k$ is $G_W(x,u)$. The same calibrated sum at any fixed law tends to $G_W(x,\mu)$ after subtracting the corresponding shared cost with $H(\mu)$ in place of $\log m$. On rational laws use repeated slots to evaluate that value by [the arithmetic information identity](sampling.md). On real laws take limits of those **numbers**. No common representation of an irrational finite law by finitely many uniform slots is being claimed.

## 6 · Finite distances and a test for exactness

For a fixed configuration in the Euclidean plane let $M_0=\max_{v\in B}\|v\|_2+\max_j\|x_j\|_2$. For $s>0$ define
$$
E_s=M_0\log m\sum_{v,v'\in B,\ v\ne v'}
  \arcsin\!\left(\min\left\{1,\frac{M_0}{s\|v'-v\|_2}\right\}\right).
$$
For $t>1$,
$$
0\le R_t(\mu)-G_W(x,\mu)\le E_{t-1}. \tag{8}
$$
Indeed in (5) a positive contribution outside the chamber of $v$ requires $0<h_Z(g)-g\cdot v\le M_0/(t-1)$. For a maximizing vertex $v'$ this is a strip $0<g\cdot(v'-v)\le M_0/(t-1)$. Its half arc length is at most the indicated arcsine. Bound the integrand by $M_0$ and sum over ordered pairs. The lower bound follows from monotonicity and the limit in both geometric models, and (8) passes through the finite-place comparison. This is a conservative estimate for a fixed placement.

There is also a finite error for the actual price. Put $q_C=(f_C)_*u$, and
$$
d_i=c_i+\sum_C w_C(-\log q_C(f_C(i))),\qquad \bar d=m^{-1}\sum_i d_i.
$$
All used probabilities are positive. For $c_i=0$, $\bar d=G_W(x,u)$. Then
$$
0\le P(T_t(a))-tW(Z)\log m-\bar d
\le E_{t-1}+\frac{(\max_i d_i-\min_i d_i)^2}{8t W(Z)}.
\tag{9}
$$
The lower bound tests at the uniform law. For the upper bound replace each entropy in (1) by cross entropy against $q_C$. Apply (8) then the Gibbs variational formula with temperature $T=tW(Z)$. The excess is at most $E_{t-1}+T\log(m^{-1}\sum_i e^{(d_i-\bar d)/T})$. The log moment function of the centered values vanishes with its derivative at zero. Its second derivative is their variance under exponential reweighting, at most one quarter of the squared range by comparison with the midpoint. Integrating twice gives (9). In particular the error is $O(1/t)$ for fixed data with $W(Z)>0$.

**A falsifiable strengthening.** In the geometric Euclidean model, for a given law the initial excess over (1) is exactly
$$
\Phi_0(\mu)-G_W(x,\mu)=
\sup_{t\ge0}\left[\Phi_0(\mu)+tW(Z)H(\mu)-\Phi_t(\mu)\right].
\tag{10}
$$
Every term inside the supremum is nonnegative. Thus equality at the start holds exactly when duplicating the records to all those translates always costs the full shared-label allowance at the type level. A strict saving at even one distance disproves equality for that law. For the optimized price one must take account of the maximizing laws too. For instance at the uniform law the type price may differ from the price of an unrestricted tensor.

The triangle bounds in [cuts.md](cuts.md) and the [quasigroup examples](latin.md) give exact cases and controls. The latter prove equality of the actual price with the uniform cut sum by a separate argument. The initial price of the six-pair relation of [latin.md, §3](latin.md) is a useful unresolved test. Its value after one extra displacement is [calculated exactly](finite.md). Its uniform law is transitive, so it maximizes the type price. Its single-symbol digit scheme fails, and that fact alone does not establish a positive difference in (10).

## Review priorities

1. Check that the **same term** is copied to all translated sites. Independent copies would change the experiment.
2. Check local encodability and the order of the limits in §3. Only the complete label can select a good subset globally.
3. Check how the residual in (3) changes with the sites and how the generic rotations in §5 are selected. Calibrating one length separately at a time would fail to calibrate the joint cuts.
4. Distinguish the comparison at positive scale from the two homogeneous geometric endpoints. The claimed transfer concerns centered records, and makes no identification of the entire space of arithmetic tensors, the Witt construction or the proofs of the upstream arithmetic theorems.

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=92
[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=29
