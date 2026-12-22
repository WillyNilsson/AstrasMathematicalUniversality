# V87 · Calibrating information with two coins

CALIBRATE-087, PINCH-087 and COMPARE-087. The proofs use both projects' definitions in [one Lean build](lean/README.md). [Sources](sources.md) describes the published ingredients. [The wire note](arena.md) concerns operations and [the charge note](charges.md) the passage to number fields.

**The question.** If entropy is squared length, what can the distance between two reports mean? Entropy of each report separately cannot answer it. A single experiment with two independent coins suffices once the structure below is in place.

## 1 · The theorem

All logarithms are natural. A report $F$ is any function of a uniform nonempty finite source $\Omega$. Only the image matters. Write $F\succeq G$ when $G$ is determined by $F$. Put $J=(F,G)$ and write
$$
V(F,G)=H(F\mid G)+H(G\mid F)=2H(J)-H(F)-H(G).
$$
This is variation of information. Use $D(F,G)$ for **squared** distance between the corresponding readings. Make these assumptions on a system available on every finite source.

* On each source all readings lie in a CAT(0) space. Their squared distances to a fixed origin are $H(F)$. Their squared distances to a common center are $(\log|\Omega|)/4$.
* If $F\succeq G$, then $D(F,G)\le H(F)-H(G)$.
* Pulling both reports back by a map with equal-size fibers preserves $D$. Taking a pair of independent copies of both reports doubles $D$.

Then these conditions are equivalent.

1. For the two projections of two independent fair bits, $D=2\log2$.
2. On **every** finite source and for **every** two reports, $D(F,G)\ge V(F,G)$.

Any one pair of independent coordinate reports on a uniform rectangle of side sizes at least two with squared distance equal to the log of its area can replace the two bits. In particular every refinement inequality is then equality. The equivalence is `Readings.calibration_iff`, with `Readings.rectangles` giving the stronger input option. The necessity follows from the diameter bound on the common sphere.

**Control.** On each source take $r_F=\mathbf1_{[0,H(F)]}$ in real $L^2([0,\log|\Omega|])$, origin zero and center $\tfrac12\mathbf1$. These give $D=|H(F)-H(G)|$ and meet every structural assumption. The two independent bits have distance zero. Even the exact refinement rule alone cannot replace the experiment.

## 2 · Getting every rectangle from one

Here are details of the sufficiency proof in [Geometry](lean/V87/Geometry.lean), [Carry](lean/V87/Carry.lean) and [Calibration](lean/V87/Calibration.lean).

The CAT(0) four-point inequality through $J$ and the origin gives $D(F,G)\le H(J)\le H(F)+H(G)$. When $F,G$ are opposite ends of a diameter, squared comparison forces their midpoint to be the sphere center. Thus for any $Z$,
$$
D(Z,F)+D(Z,G)\ge D(F,G).
$$
On a calibrated rectangle replace the first coordinate $F$ by any function $Z$ of it. The refinement bound and $D(F,G)=H(F)+H(G)$ give $D(Z,G)=H(Z)+H(G)$. In particular reducing a side by any balanced map keeps calibration. Duplicate the rectangle and reduce just one side back to its old size. This supplies arbitrarily large calibrated partners for either fixed side.

**The one-bit step.** For $q\le m$ label a uniform point in $[q]\times[m]$ by $K=i m+j$ with zero-based indices. Rewrite $K=u q+v$ in $[m]\times[q]$. Then
$$
i=\lfloor u q/m\rfloor+c,\qquad c\in\{0,1\}.
$$
The report $Z=\lfloor u q/m\rfloor$ is a coarsening of the $m$-coordinate. Given the same bit $c$, either $i$ or $Z$ determines the other. The joint report and the weak refinement rule give $D(i,Z)\le4\log2$.

Let $B$ be the opposite coordinate and $m$ a calibrated partner large enough for $q$. On the extended rectangle $D(Z,B)=H(Z)+H(B)$. CAT(0) Cauchy–Schwarz with the origin and $B$ gives
$$
\big[(H(i)-D(i,B))-(H(Z)-D(Z,B))\big]^2
\le4H(B)D(i,Z).
$$
Balanced pullback identifies the left side with the square of the calibration error $E(q,B)=\log q+H(B)-D(i,B)$ on the desired rectangle. Thus $E^2\le16(\log2)H(B)$. After $k$ doublings the error scales by $2^k$ and the right side scales by $2^k$. Arbitrarily large partners remain available for the doubled coordinate. Divide by $4^k$ and let $k$ grow. This calibrates all first sides against $B$. Repeat after interchanging coordinates to get all rectangles.

## 3 · Passing to dependent reports

We adapt the binning argument in OpenAI, *Adelic comparison for tensors and Hodge filtrations*, Lemma H.4, pp. 187–188. The proof from here only needs a class of sources closed under products, containing powers of some radix $b\ge2$, and the split law $D(F(A),B)=H(F(A))+H(B)$ on independent coordinate sources of this class. Thus the same proof works directly on OpenAI's prime-power alphabets. AAC has the full finite-source version.

**The finite entropy estimate.** Put $h=H(F\mid G)$ and let $\sigma^2$ be the variance of $-\log p(F\mid G)$ on the source. For each $u>0$ there is a size $m=b^k$ with
$$
h-3u-\log b\le\log m\le h
$$
and a permutation of $\Omega\times[m]$ preserving $G$ whose second output $Z$ satisfies
$$
H(Z\mid F)\le\log2+(\sigma^2/u^2+2/u)h .
\tag{1}
$$
In particular $Z$ is exactly uniform and independent of $G$. See [Binning](lean/V87/Binning.lean), [Repair](lean/V87/Repair.lean) and [Cost](lean/V87/Cost.lean). Here is the calculation.

For $h\ge3u$ choose the largest radix power with $\log m\le h-3u$, and choose a random assignment of the $F$ labels to $m$ bins, independently and uniformly. In one $G$-fiber with probabilities $p_i$, the expected positive excess over uniform is at most
$$
\sum_{p_i>\tau}p_i + m\tau/\delta+\delta.
$$
Indeed remove the large atoms, whose contribution is bounded by their mass. The expected sum of squared deviations of the remaining bin masses from their means is at most $\sum_{p_i\le\tau}p_i^2\le\tau$ by the pairwise collision calculation. For each bin use the bound $r_+\le\delta/m+(m/\delta)r^2$ on the centered mass. Set $\tau=e^{u-h}$, $\delta=e^{-u}$. Average over $G$ and use Chebyshev on the large atoms to get at most $\sigma^2/u^2+2/u$.

Fix one assignment attaining the average bound. On the enlarged source each fiber has an integral target size per bin. Reassign only the surplus to deficits and complete the assignment to a permutation preserving $G$. The error event that $Z$ differs from its proposed function of $F$ has probability bounded by the previous excess. Record the event and, on error, at most $\log m$ more information to obtain (1). For $h<3u$ use $m=1$.

**From bins to angles.** By CAT(0) Cauchy–Schwarz on the readings of $F,(F,Z)$ against $Z$ and the origin, the weak refinement inequalities give, for $0<a<1$,
$$
H(F)-D(F,Z)\ge(1-a)H(Z)-H(Z\mid F)/a.
$$
Make another bin $Y$ with the roles reversed on a separate auxiliary coordinate. Use balanced pullback and the preserving permutations to apply the split law exactly to $D(G,Z)$ and $D(F,Y)$. The quadrilateral inequality and $D(Z,Y)\le H(Z)+H(Y)$ give
$$
D(F,G)\ge H(F)-D(F,Z)+H(G)-D(G,Y).
$$
Apply the bounds to $N=2^k$ independent copies. Both conditional means and both variances scale by $N$, as does $D$. For fixed $a$, use $u=\epsilon N$ with $\epsilon>0$, divide by $N$, then let $N\to\infty$, $\epsilon\to0$, $a\to0$. This proves $D\ge V$. There is no assumption of positive probability for unobserved label pairs. See [Angle](lean/V87/Angle.lean), [Copies](lean/V87/Copies.lean) and [Universal](lean/V87/Universal.lean).


## 4 · An upper bound from any common report

Take $W$ determined by each of $F,G$. The constant report is always available. Set
$$
T=H(J)-H(W),\quad M=I(F;G)-H(W),\quad
x=H(F)-H(W),\quad y=H(G)-H(W).
$$
Then $T-M=V$, $x+y=T+M$ and $0\le M\le T$. There is an upper bound
$$
\boxed{V\le D,\qquad TD+M^2\le T^2.}
\tag{2}
$$
For the upper side only the exact refinement distances matter. The squared distances to $W,J$ from $F$ are $x,T-x$, and from $G$ are $y,T-y$. At fraction $s$ along the segment from $W$ to $J$ they are bounded by $(1-2s)x+s^2T$ and $(1-2s)y+s^2T$. This is squared CAT(0) comparison. Use the triangle inequality and square with factor two. Choose $s=(x+y)/(2T)$ when $T>0$. When $T=0$ the four points coincide. This is [Return](lean/V87/Return.lean), also valid for any OpenAI `Reaches` with its normalization $t^2 v$. In that statement $TD+t^2vM^2\le t^2vT^2$.

For arbitrary nonnegative $a,b$ let $p=ax+by$. The weighted version is
$$
TabD\le p((a+b)T-p).
$$
Use the weighted squared triangle inequality through the same intermediate point, with fraction $p/((a+b)T)$ when defined. See [Pinch](lean/V87/Pinch.lean) for the AAC version. Minimizing over positive weights gives, for $T>0$,
$$
D\le\frac{\big(\sqrt{x(T-y)}+\sqrt{y(T-x)}\big)^2}{T}.
$$
Indeed expand the weighted right side divided by $ab$, then minimize $a x(T-x)/b+b y(T-y)/a$ by the arithmetic-geometric mean inequality or a limit at a zero endpoint. This optimization is a hand deduction.

If $M=0$, both sides of (2) give $D=V$. This includes independent reports, nested reports, and reports consisting of a common part plus conditionally independent remainders. Taking $W$ to be the component of the observed bipartite support graph gives the finest deterministic common part. Each report determines that component, and any common function must be constant along the edges, hence on each component.

**Why the geometry matters.** Consider three equally likely worlds and the three reports “is the world $i$?”. Each entropy is $\log3-\frac23\log2$, each pair determines the world, and each squared pair distance is at least $\frac43\log2$. In Hilbert space the three readings would all have squared distance $\log3/4$ from the midpoint of the empty and complete readings. The sum of the three squared pair distances would be at most $9\log3/4$, strictly smaller than $4\log2$ since $3^9<2^{16}$. Thus even these five points cannot embed isometrically in Hilbert space. [Three](lean/V87/Three.lean) proves this for AAC. Conversely [Fold](lean/V87/Fold.lean) gives an actual `Reaches` example collapsing the three intermediate reports while keeping all required refinement distances. It violates the lower bound. The extra product and independence assumptions do real work.

## 5 · Comparing the two implementations

In an AAC entropy cone use the actual centered families `infoComp` (or `info` on finitely supported sample variables). The center is half the complete reading. The identities of §1 follow from uniform presentation, the independent product, the squared norm theorem and the weak refinement inequality. The two-bit condition follows from independence. [Transfer](lean/V87/Transfer.lean) proves the exact refinement rule and the general lower bound. [Interface](lean/V87/Interface.lean) identifies the two Shannon definitions on uniform sources and gives `TemperatureCalibration.Reaches` at every nonnegative time and scale. On the other side [Arena](lean/V87/Arena.lean) obtains the sphere, pullbacks and split law directly from the actual OpenAI Arena and proves the same lower bound.

There is also a signed measurement, with a sign convention worth recording. Choose a uniform presentation $E$ of an admissible source, a number field, any AAC filtration cone $X$, any finite prime $P$, and any OpenAI Arena $R$. Compare
$$
S_R=-R.\mathrm{entropy}(R.\mathrm{read}(F,1),G),\qquad
S_P=B_P(\mathcal I(F\circ E),\mathcal I(G\circ E)).
$$
The first quantity is the negative of a Busemann value. On the information sector the second equals the generic polarization, independent of $P$, by [the height argument](charges.md). Define $h=H(G\mid F)$, $q=H(G)$, $k=q-S$ for either score. The joint result is
$$
h\le k\le\sqrt{qh},\qquad
2T(k-h)\le M(T-M).
\tag{3}
$$
This is `V87.both`. At $T=0$ we have $h=0$ so $k=0$. Otherwise (3) implies
$$
|S_R-S_P|\le \min\big(\sqrt{qh}-h,\ M(T-M)/(2T)\big)
\le \min(q/4,T/8).
$$
In particular both scores equal $H(W)$ when $M=0$. Also $k=0$ in either model exactly when $F$ determines $G$.

For a cone (3) follows by polarization in (2) and Cauchy–Schwarz against the change from $F$ to $J$. For a general Arena use the upper bound on distance to a ray at time one, $D\le H(F)+H(G)-2S_R$, for the first inequality. Compare the Busemann value at $F$ to that at $J$ for the square-root bound. For the last inequality use (2) at every equal time $t$ with the factor $t^2$. If rays $r,s$ start together and $a\,d(r(t),s(t))^2\le b t^2$ for all $t$, compare $r(1)$ to $s(t)$ along the segment $[r(0),r(t)]$ at fraction $1/t$ for $t\ge1$. Subtract the leading term $t^2\|s\|^2$, divide by $t$ and take limits. This gives
$$
a(\|r\|^2+\|s\|^2+2b_s(r(1)))\le b.
$$
Apply it with $a=T$, $b=T^2-M^2$. See [Radial](lean/V87/Radial.lean), [Price](lean/V87/Price.lean), [LocalCost](lean/V87/LocalCost.lean) and [Bridge](lean/V87/Bridge.lean).

Finally [Reduction](lean/V87/Reduction.lean) proves that ordinary reduction at **one fixed prime** takes an arbitrary finite-site information point to its residue-field counterpart. It extends the source's uniform-variable calculation by using a projection onto invariants and equality of norms. Its squared-distance contraction on these observations is at most $T/4$, by comparing (2) in the two cones. The distinct scaled Rees operation preserves all these distances exactly, including different times on the two rays. See [the construction](charges.md) and [the precise wire tests](arena.md) for what does and does not extend to other states.
