# V88 · Linear tests improve on every complete helper of the relay form

DETECT-088 and SPARSE-088. Hand proofs for review. The [checks](../../diagnostics/linear88.py) test the finite maps and the numerical inequalities. The exact price of the six pairs remains open.

**Idea.** Use two coordinates to represent each color by a vector. Equality of two colors can be tested by taking a determinant. We can apply many such tests at once. The result can carry a label identifying which of many copies of our target we have. That label is useful because we can charge for it separately. The improvement at a right angle is very small. The structural point is that it strictly beats the optimum in [relay.md](relay.md), even allowing arbitrarily many complete helpers in that construction.

## 1 · Setting and signs

Use either geometric price $P$ of [V87, translation](../v87/translation.md) with its own wire norm and log width $V$. Write
$$
L=\log3,\quad k=\log2,\quad J=L-k,\qquad
u_0=(1,0),\quad u_1=(0,1),\quad u_2=(1,1).
$$
We compare the original six-pair tensor $T$ at $0,x,y$ with a tensor $M_x$ at $0,x,z$ which sends a vector to $z$ while sharing a color between $0$ and $x$. The two tensors are
$$
T=\sum_{i\ne j} e_{ij}\otimes e_i\otimes e_j,\qquad
M_x=\sum_i e_i\otimes e_i\otimes u_i .
$$
Here and below the color alphabet is $\mathbb Z/3$ and the coefficient field or ring is separate. Define $M_y$ the same way, at $0,y,z$.

We use additivity on products, convexity and homogeneity in positions, monotonicity under local maps with entries $0,\pm1$, and the ordinary bound for copying a **basis** label. For the geometric field price see [ERH §§4.1–4.2][erh] and [§6.1][tap]. For the [AAC rules][aac] the [local matrix lemma](rigidity.md) covers local matrices with entries $0,1,-1$ directly. It applies for each fixed finite-format map however large, including maps which combine basis states and signs. We use only tensors with a unit entry when taking logarithms. For the AAC copying bound see [`size_refineByFibres_le_mul_exp_sub`][copy], applied before erasing any of the original labels. We never assume a copying bound with the vector dimension substituted for the number of labels.

## 2 · A determinant test with a recoverable index

For every $z$ we have
$$
\boxed{P(T)+J\|z\|\ \le\ P(M_x)+P(M_y).} \tag{1}
$$

A [deterministic alternative](group.md) achieves a constant factor of the target number of shifts, with the same surviving difference set for each. The independent random proof below allows different surviving sets.

**Choosing the shifts.** Take $n$ copies, $G=(\mathbb Z/3)^n$, and $D=\{1,2\}^n$. Use $m=\lfloor(3/2)^n/n\rfloor$ independent uniform shifts $\delta\in G$, keeping their indices distinct during the sampling. In its translate $\delta+D$, a point is called unique if it belongs to no other translate. Conditional on the shift at any one index, each of its $2^n$ points has probability at most $(m-1)(2/3)^n\le1/n$ of being nonunique. By expectation there is a family with at most $m 2^n/n$ nonunique occurrences in total. Discard every translate having fewer than $2^{n-1}$ unique points. For all sufficiently large $n$ this leaves $h\ge(1-2/n)m$ shifts, with distinct values, and sets $R_\delta\subseteq\delta+D$ consisting of at least $2^{n-1}$ points each. Every $R_\delta$ misses **all** other translates, even before discarding. Thus $(\log h)/n\to J$.

**Applying the test.** At $z$ on $(M_x\otimes M_y)^{\otimes n}$ use a linear map with one row per retained shift. Its entry on the input word pair $i,j$ of colors, after applying it to the two product vectors, is
$$
\prod_{\ell=1}^n \det(u_{i_\ell},C^{\delta_\ell}u_{j_\ell}),\qquad
C=\begin{pmatrix}0&-1\\1&-1\end{pmatrix}.
$$
Each determinant is a bilinear form, hence the product specifies a linear functional on the grouped tensor factors. The three lines are cycled by $C$, and $C^3=I$. Every entry of the local matrix is $0$ or $\pm1$. The product is nonzero precisely for $i-j\in\delta+D$, in which case it is $1$ or $-1$. At $0$ we have the full pair. There we discard unless $i-j$ belongs to some $R_\delta$, correct the sign and record $\delta$. The result $U$ retains $i,j$ at $0$, their respective copies at $x,y$ and the label $\delta$ at $0,z$. It is a tensor of distinct unit entries. Its price is at most $n(P(M_x)+P(M_y))$.

**Reconstructing the target.** There need not be a common set of surviving pairs across the shifts. For each $\delta$ translate $R_\delta$ back by $-\delta$. Its density in $D$ is at least one half. Coordinatewise sign changes act transitively on $D$. There are $n+1$ such maps, chosen separately for each $\delta$ and allowing repetitions, whose images of $R_\delta-\delta$ cover $D$. Indeed for $n+1$ uniform independent maps the expected number of uncovered points is at most $2^n2^{-(n+1)}<1$. Each map on differences is implemented on words as
$$
(i,j)\longmapsto(\sigma(i-\delta),\sigma j)
$$
with a diagonal sign matrix $\sigma$ over the **color alphabet**. For fixed $\delta$ and fixed map, these are separate permutations on the two words. All input pairs with difference in $R_\delta$ survived, so the images cover every pair with difference in $D$. Assign each desired pair to its first covering map and discard duplicates at the origin.

These permutations use $\delta$ at both observers. Here is why the extra cost of that control can be removed. Fix $0<\epsilon<1$ and append $\delta$ to the sites $\epsilon x,\epsilon y$ by copying from $0,z$ at cost at most $(W_\epsilon-\|z\|)\log h$, with
$$
W_\epsilon=V(\{0,z,\epsilon x,\epsilon y\}).
$$
Freeze those tags and the original $0,z$ tags. Let $p(s)$ be the price when just the two word legs of $U$ are placed at $sx,sy$. At $s=0$ the price is exactly $W_\epsilon\log h$, since all the word data are at the origin and each retained block is nonempty. At $s=\epsilon$, supply an extra independent label of size $n+1$ at the four tag sites. It selects a covering map. Permute locally at the observers, perform the indicated discards and relabeling at the origin and erase the extra label by mapping each of its remaining basis states to one. This produces the shared $h$-label times $n$ independent copies of $T$ scaled by $\epsilon$. It follows that
$$
 W_\epsilon\log h+\epsilon nP(T)
 \le p(\epsilon)+W_\epsilon\log(n+1)
 \le (1-\epsilon)W_\epsilon\log h+\epsilon p(1)+W_\epsilon\log(n+1).
$$
The second step is joint convexity. At $s=1$ the copying estimate gives $p(1)\le P(U)+(W_\epsilon-\|z\|)\log h$. Cancellation now yields
$$
nP(T)+\|z\|\log h
\le n(P(M_x)+P(M_y))+\epsilon^{-1}W_\epsilon\log(n+1).
$$
Take $n\to\infty$ after dividing by $n$, at fixed $\epsilon$ (for example $1/2$). This proves (1).

## 3 · Sending the three vectors more cheaply

Write
$$
H(p)=-p\log p-(1-p)\log(1-p),\qquad
b(p)=H(p)-pk,\quad 0<p<1/3 .
$$
A dictionary of vector words can use fewer than $3^n$ entries at the cost of allowing more than one term per input. Specifically, there exist lists with at most $\exp(n(L-b(p))+o(n))$ entries, each a product of the $u_i$, such that every allowed word of $n$ vectors is a signed sum of at most $\exp(npk)$ entries.

**Proof.** Independently omit one uniform color at each position. The two remaining vectors form an integral basis at that position. A fixed input has at most $\lfloor pn\rfloor$ omissions with probability at least
$$
r_n=\binom n{\lfloor pn\rfloor}(1/3)^{\lfloor pn\rfloor}
               (2/3)^{n-\lfloor pn\rfloor}.
$$
Choose $\lceil (nL+1)/r_n\rceil$ product bases independently. The probability of missing some input is at most $3^n e^{-nL-1}<1$. List every one of the $2^n$ basis elements for each selected basis. The binomial estimate gives the stated list size. For each input choose one qualifying basis. Since each omitted vector is a signed sum of the two others, the expansion contains at most $2^{\lfloor pn\rfloor}$ terms. Repeated elements of a list can be kept as distinct indices.

**Cutting off the corner.** Take interior points $A\in[0,z]$, $B\in[x,z]$ for a nondegenerate triangle $0,x,z$ and put
$$
d=V(\{A,B,z\})-\|A-B\|,\qquad W_x=V(\{0,x,z\}).
$$
The half-perimeter of the hull of $0,x,A,B$ is $W_x-d$, by replacing the path $A,z,B$ by the chord. Then
$$
\boxed{P(M_x)\le L W_x-d b(p)+pk\|A-B\| .} \tag{2}
$$

Share the full input word at $0,x,A,B$ for $nL(W_x-d)$. Supply a separate label of size $2^{\lfloor pn\rfloor}$ between $A,B$ to select a term in the expansion. Using the local full word and that label, both points can determine the dictionary index. Pad a short expansion by selecting arbitrary indices and discarding the padding at $A$ at the end. Apply the ordinary copying inequality from $\{A,B\}$ to $\{A,B,z\}$ to send the dictionary index at cost at most $d(n(L-b(p))+o(n))$. At $z$ map the index to its actual product vector. At $A$ apply the sign and discard the padding. Erase the registers at $A,B$ by summing their remaining entries. The surviving sum is exactly $M_x^{\otimes n}$. Divide by $n$ to get (2). Endpoints on the two sides can also be used when the same geometry holds, by taking a limit from the interior.

Whenever $d>0$, the gain in (2) is positive for sufficiently small $p$. The best gain from this choice of corner is
$$
 d\log\left(1+2^{-1-\|A-B\|/d}\right)
$$
by maximizing the elementary binary entropy expression. In particular (1) with the two terms of (2) at $p\downarrow0$ gives precisely the [one-helper price](relay.md) at $z$. A positive gain on either side beats that bound at the same $z$.

## 4 · Unit Euclidean right angle

Take the minimizing helper from [relay.md, §3](relay.md),
$$
s=\sqrt{L^2-k^2},\qquad t=\frac{1-k/s}{\sqrt2},\qquad z=\frac t{\sqrt2}(x+y).
$$
The two equal distances $\|x-z\|=\|y-z\|$ are greater than $t$. At $z$, the angle between $0-z$ and $x-z$ has cosine $-k/L$. On the two rays take $A,B$ at distance $t$ from $z$ (so $A=0$). Thus
$$
a=\sqrt{(1+k/L)/2},\qquad \|A-B\|=2at,\quad d=t(1-a).
$$
The other observer gives the same calculation. By (1) and (2),
$$
P(T)\le L+(k+s)/\sqrt2
 -2t\big[(1-a)H(p)-(1+a)pk\big].
$$
The optimized value on the right is about $2.191441895715$. Here is an easier strict certificate, also [checked by rational arithmetic](../../diagnostics/linear88.py). Choose $p=2^{-20}$ and use $H(p)\ge20kp+p(1-p)$ by $-\log(1-p)\ge p$. The improvement over the best complete helper is therefore at least
$$
2tp\big[(19-21a)k+(1-a)(1-p)\big]>3\cdot10^{-8}.
$$
For the last inequality one can use $t>0.132$, $a<0.9031$ and $k>0.6931$, using that $19-21a$ is still positive at that upper bound. With the relay optimum below $2.191441929$, this gives
$$
\boxed{P(T)<2.1914419.}
$$
This is a hand proof using the linear tensor operations. Its strict saving is tiny and does not settle whether the [previous lower bound](../v87/finite.md) is sharp.

**The angular threshold also changes.** At equal unit radii with half-angle $\beta$ satisfying $\cos\beta=k/L$, the one-helper bound has right derivative zero at $t=0$ along the bisector. For small $t>0$ the corner with equal sides $t$ is still available. Its ratio $\|A-B\|/(2t)$ tends to $a$ above as $t\downarrow0$. Thus the gain divided by $t$ has positive limit at the fixed $p=2^{-20}$. This gives a strict improvement over $2L$ at the former threshold and, fixing one such positive $t$ and using continuity of the bound, on an interval of larger angles. It does not identify the true threshold of the tensor price.

[erh]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=28
[tap]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf#page=38
[aac]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Seed/Tensor/Functional.lean#L95-L118
[copy]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/New/Model/Gaussian/Layout/TwistedProduct.lean#L149-L174

## 5 · Verification boundary

[Detector.lean](lean/V88/Detector.lean) checks the bilinear formula, the sign squares and the product test including subgroup uniqueness. [Gain.lean](lean/V88/Gain.lean) checks the elementary logarithm and radical estimates, the lower bound on the saving at $p=2^{-20}$, and the implication from the displayed sparse upper bound to $P<2.1914419$. The premise of `conditional_bound` is exactly the missing tensor inequality for that choice of $p$. It is a hand proof here. The result is a strict upper improvement, with no change to the inherited lower bound. [Limits](limits.md) explains the scope of three obstructions to pushing this argument further.
