# V87 · Extending an arithmetic information cone to a wire model

WIRE-087 and DISK-087. **Status.** The finite operations below and the consequences of an extension are checked in [the joint Lean build](lean/README.md). The existence argument by completion and harmonic disks is a proof draft. The last section gives tests which hold for any two models without relying on this existence argument.

## 1 · A precise target

Fix the prime in OpenAI's `PeriodBounds.Digit`. An admissible alphabet has cardinality a power of that prime, including one. Take any AAC `ModP.EntropyCone` $X$ in universe at most `Type 1`. We use precisely the fields in [OpenAI's definition of Arena](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/OAI/NumberTheory/Transcendence/PeriodBounds/Entropy/Base.lean#L40-L87). For $A$ admissible let $C(A)$ be the AAC space of centered families on $A$, and use the empty space on all other types. A centered family assigns a point of $X$ equivariantly to each uniform presentation of $A$.

**Proposed extension theorem.** There is an Arena $R$ with isometric inclusions $i_A:C(A)\to R(A)$, commuting with products and bijections and sending the ray $t\mathcal I(f)$ to $R.\mathrm{read}(f,t)$ at every $t\ge0$. This is precisely the data of `V87.Families.Extension`. If such an extension exists for the arithmetic cone of a number field, the same readings are available in such an Arena and in the local Rees CAT(0) space at every finite prime, with **exact** agreement of signed measurements.

The last implication is [Extension.lean](lean/V87/Extension.lean), assuming an extension, and [Readout.lean](lean/V87/Readout.lean) for the unconditional Rees realization. The claimed existence of $R$ is the subject of §§2–5. This targets the stated Arena interface. Additional laws on an arithmetic state model, tensor functionals, choices of holomorphic interpolation in a specific construction and compatibility of all places are separate questions.

## 2 · Operations that are already present

Write $x\boxtimes y$ for the independent product, $e_*x$ for transport by a bijection, $U_A=\mathcal I(\mathrm{id}_A)$ and $S_u x=x\mathbin{\dot+}uU_A$ for $u\ge0$. By [Wires.lean](lean/V87/Wires.lean) and [Register.lean](lean/V87/Register.lean),

1. $C(A)$ is complete CAT(0). Transport is pullback along $e^{-1}$. These maps give OpenAI's actual `Wires`, `IsometricGates` and `Nice` structures. Thus products have the $\ell^2$ metric. Associativity here uses independence of registers. Cone addition on unrelated points need not be associative.
2. The rays $t\mathcal I(f)$ obey all the reading identities for nonnegative times, including products of arbitrary statistics and exact refinement distances. The anchor ray $tU_A$ has squared speed $\log |A|$. The translations $S_u$ are isometries onto their images, commute with bijections, satisfy $S_u(x\boxtimes y)=S_u x\boxtimes S_u y$, and $S_u S_v=S_{u+v}$. Their orbits have the anchor speed. The last two assertions about composition and speed are in `Extension.lean`.
3. For a state on $A\times B$ let $p x,q x$ be nearest projections to the two factors, viewed as states on $A,B$. They are contractions. For $x$ on $A\times B$ and $y$ on $B$, swapping the two $B$ registers in $x\boxtimes y$ and projecting back to the first $A\times B$ gives $p x\boxtimes y$. This follows from AAC's `CenteredFamily.map_prod` on independent inputs. Hence the distance from $x$ to $p x\boxtimes y$ is at most the swap displacement. This also implements OpenAI's `Saturated` circuit class on these states.

**The two-copy test.** On $(A\times B)^2$ let $\sigma$ exchange the two $A$ coordinates. For $x\in C(A\times B)$ put $m(x)=d(x\boxtimes x,\sigma_*(x\boxtimes x))$. Then
$$
d(x,p x\boxtimes q x)\le m(x)\le 2\sqrt2\, d(x,a\boxtimes b)
\quad\text{for all }a,b.
\tag{1}
$$
Projecting the exchanged pair to its first register gives $p x\boxtimes q x$ by the same product argument. The upper bound follows by the triangle inequality through $(a\boxtimes b)^{\boxtimes 2}$ which is fixed. So zero motion detects products exactly. See [Swap.lean](lean/V87/Swap.lean). This test acts on **two copies**. The Arena field `flipPair` acts on one register and requires a limit. The next construction implements that change.

## 3 · Completing the operations

Put $A_0=A$, $A_{n+1}=A_n\times A_n$. Always use the canonical regroupings of product coordinates. At stage $(n,k)\in\mathbb N^2$ take $C(A_n)$ with distances multiplied by $2^{-n/2}$. The maps increasing $n$ and $k$ respectively are
$$
x\mapsto x\boxtimes x,\qquad x\mapsto S_1x .
$$
They commute and are isometries. Use the metric direct limit (compare two representatives at any common later stage) and complete it to form $R(A)$. The initial inclusion is isometric. All stages are CAT(0) and the maps preserve geodesics by uniqueness, so the union is geodesic and satisfies squared comparison. For limits of endpoints the segments converge uniformly by convexity of distance. Passing comparison to limits proves completeness and CAT(0) in the required sense. Empty spaces stay empty, and a register of cardinality one has a single state by the product swap law and the squared product distance.

At a common stage pack by the independent product and regroup $A_n\times B_n$ as $(A\times B)_n$. Transport by $e$ uses the coordinatewise bijection $e_n$. These commute with the stage maps by §2 and reordering of independent copies. All circuit identities at common stages are the finite ones with these regroupings. In particular the two ways of associating three products reorder the same entries in the same order. For the unit object the unique state is preserved. Extend by the metric identities to the completion. This proves the circuit and isometry fields. For $t\ge0$ use the initial readings, and for negative times one may define `read` to be its value at zero since the fields in question concern only nonnegative times.

The isometries $S_u$, $u\ge0$, descend because they commute with the transitions. They become onto. A predecessor of $x$ at stage $(n,k)$ under $S_u$ is $S_{r-u}x$ at stage $(n,k+r)$ for any integer $r\ge u$. Inverses on the union extend to the completion. This gives a continuous real action, with every orbit of speed $\sqrt{\log |A|}$ since $\log|A_n|=2^n\log |A|$. Use the orbit of the initial origin as anchor. Every orbit is a parallel line, at constant synchronized distance from the anchor. To check the precise `healthy` condition, at a point $z$ of any orbit compare the two Busemann functions of the anchor to those of this orbit at the origin. Equivalently, on the dense union write $z=[x,n,k]$. For $t\ge k$ the squared distance to the positive anchor is
$$
2^{-n}\big(\|x\|^2-2(t+k)\langle x,U_{A_n}\rangle+(t+k)^2\|U_{A_n}\|^2\big).
$$
For the negative anchor translate both points by $t-k$ to compare $S_{t-k}x$ and $0$ at the same stage. The squared distance has the same polynomial with $t$ replaced by $-t$, by `shift_norm`. The two scaled Busemann limits sum to zero. This also holds at zero speed and passes to limits by continuity. The anchor product and transport laws hold by equivariance of translation.

## 4 · Detecting products in one limiting register

For fixed $r\ge0$ define $\sigma_r$ on stages $n\ge r+1$ of $R(A\times B)$. In each consecutive group of $2^{r+1}$ coordinates swap the two $A_r$ halves and leave the $B_r$ halves untouched. This is a permutation, commutes with the next duplication and with $S_1$, and so gives an involutive isometry on the completion. These are the proposed `flipPair r`. Acting after packing two systems and regrouping is exactly packing after acting in each one. The same index $r$ swaps the same positions in both. For nonadmissible products the conditions are vacuous, since admissibility of a product implies that of its factors.

For $x$ represented at $(n,k)$ and $r\ge n$ let $y$ be its representative at $(r,k)$. At $(r+1,k)$ the comparison is the test of (1). For $\mathcal P$ the image of the completed product map, we have
$$
d(x,\mathcal P)
\le 2^{-r/2} d(y, p y\boxtimes q y)
\le \sqrt2\,d(x,\sigma_r x).
\tag{2}
$$
In the first inequality the two factors at stage $(r,k)$ supply the trial product. In the second the scale at $(r+1,k)$ is smaller by $\sqrt2$. Conversely each product of finite-stage states is fixed for all sufficiently large $r$. The image $\mathcal P$ is closed by the product isometry and completeness. Approximate a general $x$ by a stage point at distance $\epsilon$. Distance to $\mathcal P$ changes by at most $\epsilon$ and displacement by at most $2\epsilon$ uniformly in $r$. Hence
$$
d(x,\mathcal P)\le\sqrt2\,\liminf_r d(x,\sigma_r x),\qquad
\limsup_r d(x,\sigma_r x)\le2d(x,\mathcal P).
$$
This is exactly convergence back to the state iff it is a product. In particular an arbitrary, potentially nonseparable completion needs no uniform bound on the stage at which a state appears.


## 5 · Circle means and disks

A plain choice of barycenter on each circle would still leave the disk axiom open. We give a mathematical construction for *any* complete CAT(0) target $Y$, using ordinary Dirichlet minimizers in two real dimensions. Its naturality is needed for the isometries, products and flips of §§3–4. Here we use external analysis and make no claim of Lean verification of the extension step.

We use N. J. Korevaar and R. M. Schoen, [*Sobolev spaces and harmonic maps for metric space targets*](https://doi.org/10.4310/CAG.1993.v1.n4.a4), *Communications in Analysis and Geometry* **1** (1993), 561–659. Relevant results are the trace and energy theory in §§1.8–1.12, the Dirichlet theorem 2.2, the pullback tensor in §2.3 and local Lipschitz regularity in Theorem 2.4.6. Compare Lemma 2.4.2 and Remark 2.4.3 for the variation argument, and OpenAI's [Adelic comparison](sources.md), Theorem C.5 and Proposition C.11, for related disk laws using a different construction. We check the estimate for **distance itself** since the Arena's circle axiom is an $L^1$ estimate.

For Lipschitz boundary data on the unit disk take the unique energy minimizer. An admissible competitor is the radial geodesic extension to any center value. Its Lipschitz bound follows by convexity along rays from the center and bounded radial speeds. The minimizer is locally Lipschitz in the interior. Separable image suffices for all Sobolev arguments. One can work in the closed convex hull of a countable dense subset of the boundary image, using successive rational chords and completion. Projection back to this hull is nonexpanding. For comparing two maps use a common hull. An empty target has no boundary data.

**Distance comparison.** Let $U,V$ be two local minimizers with locally Lipschitz representatives and $r=d(U,V)$. On a relatively compact region where $r>0$ take a smooth nonnegative test function $\phi$ of compact support. Move each map along the pointwise joining geodesic toward the other by fraction $\lambda=\epsilon\phi/r$, with $\epsilon$ small enough that $\lambda\le1/2$. This gives admissible competitors $U',V'$ with new separation $r'=r-2\epsilon\phi$. For any two points in the region use the shorthand $\Delta d_U^2=d(U(z),U(w))^2$ and $\Delta r=r(z)-r(w)$. The pointwise inequality is
$$
\Delta d_{U'}^2+\Delta d_{V'}^2
\le\Delta d_U^2+\Delta d_V^2+\tfrac12\big((\Delta r')^2-(\Delta r)^2\big).
\tag{3}
$$
This is `V87.variation` in [Energy.lean](lean/V87/Energy.lean). Apply squared comparison on the two joining segments in turn. The coefficient of the cross difference is $\lambda(z)(1-\lambda(w))+\lambda(w)(1-\lambda(z))\ge0$. Bound that difference by $2r(z)r(w)$ using CAT(0) Cauchy–Schwarz and expand.

Integrate against the nonnegative approximate-energy kernels and take limits, with the same normalization on scalar and metric energies. A compactly supported cutoff equal to one on a neighborhood of the variation avoids any boundary term. Minimality of both maps gives
$$
0\le \tfrac12\int(|\nabla(r-2\epsilon\phi)|^2-|\nabla r|^2).
$$
Divide by $2\epsilon$ and pass to zero, obtaining $\int\nabla r\cdot\nabla\phi\le0$. Thus $r$ is subharmonic on the positivity set and everywhere by continuity and the local submean inequality at its zeros. Here only the distance is extended across the zeros.

For global minimizers with Lipschitz boundary values the scalar distance belongs to $W^{1,2}$ and has trace the boundary distance. It is bounded above by the harmonic extension of that trace by the weak maximum principle, testing the difference with its positive part in $W^{1,2}_0$. In particular comparison to the constant value at a boundary point proves continuity there. With normalized circle measure the distance at zero is at most the integral of the boundary distance.

**Continuous data and pullback.** Approximate any continuous loop uniformly by piecewise geodesic loops. The preceding comparison gives uniform convergence of the disk solutions on the closed disk, independently of the approximating sequence. Write $H(u)$ for the resulting disk and set `wCenter` equal to $H(u)(0)$. Constants and the required integral bound follow at once.

For Lipschitz data $u,v$ and a nonconstant analytic self-map $\phi$ of the open disk continuous into the closed disk on its closure, the distance
$$
d(H(u)\circ\phi,H(v))
$$
is subharmonic. Away from the isolated critical points, restrict to neighborhoods where $\phi$ is a conformal diffeomorphism. The trace of the pullback energy tensor scales by $|\phi'|^2$, precisely the area change, so the first map still minimizes locally by change of variables. Apply (3). At a critical point the bounded continuous distance has the removable subharmonic extension. A constant $\phi$, even on the boundary, uses comparison to a constant map. The maximum modulus principle accounts for the remaining boundary-valued case. Pass to uniform approximations of $u,v$ to get the same statement for continuous data. Take $v=(H(u)\circ\phi)|_{\partial\mathbb D}$. Zero boundary distance gives equality throughout. This proves the exact `WHolo` pullback rule, including the center. A disk can be defined arbitrarily outside its closed disk, as the field only tests continuity and the rule there.

**Naturality.** A complete isometrically embedded CAT(0) subspace is closed and convex. Nearest projection to it does not increase energy and preserves boundary data in it. Thus the solution commutes with the embedding by uniqueness, first for Lipschitz and then continuous data. Energies into a product with the squared product distance add, so solutions are coordinatewise. Apply both facts to the packing maps and the isometries above. This supplies `WSpace`, `DiskSpace`, `PreservesInterpolation` and `wMap_flipPair`. Only this choice of disk interpolation is claimed. Other constructions can have additional analytic structure.

Together §§2–5 supply the fields listed in §1 on paper. In Lean the available result for the full Arena is conditional on `Extension`. An independent check of the completion, the circle-mean argument and all universe and typing conventions is a review priority.

## 6 · Consequences and an independent negative control

**If the Arena is the extension**, the map of readings is exact even for a general centered input $x$:
$$
R.\mathrm{entropy}(i x,g)=-\langle x,\mathcal I(g)\rangle,\qquad
R.\mathrm{length}(i x)=\langle x,U\rangle .
$$
This follows by computing the Busemann limits on the old isometric subspace. Thus the wire defect for the map $f:A\to B$ into a finite abelian group is
$$
\langle y,U_B\rangle-
\langle x\boxtimes y,\mathcal I((a,b)\mapsto b-f(a))\rangle .
$$
Also the AAC relation $y\le_f x$ to tolerance $\delta$ is equivalent to OpenAI's `Arena.displacement` of the same pair being at most $\delta$. The exchange of argument order is intentional. The wire gate subtracts $f$, so the induced pullback uses addition. See [Extension.lean](lean/V87/Extension.lean) and [Order.lean](lean/V87/Order.lean).

**With independent choices** of a cone and any Arena, let $x=\mathcal I(g)$ and $y=\mathcal I(k)$ for arbitrary statistics on $A,B$. Then $y\le_f x$ at tolerance zero is still equivalent to zero displacement of the corresponding Arena readings. In either model squared displacement is between one and two times the variation of information of the before and after reports. The lower bound is the [entropy theorem](bridge.md), and the upper bound follows by the triangle inequality through the joint observation and $(u+v)^2\le2(u^2+v^2)$. In particular either squared displacement is at most twice the other. The exact zero condition is
$$
g(a)=g(a')\quad\Longrightarrow\quad
\big[k(b)=k(b')\ \Longleftrightarrow\
k(b+f(a))=k(b'+f(a'))\big]\qquad\text{for all }a,a',b,b'.
\tag{4}
$$
Indeed the before and after reports must determine each other. When $k=\mathrm{id}$, this is equivalent to $g$ determining $f$, and also to zero Arena defect. This direct equivalence of the two published tests is `Families.order_defect`. These conclusions do not use §§3–5.

**Why the qualification about $k$ matters.** Adding a constant to $f$ never changes Arena defect, by relabeling the sheared statistic. Every constant map has defect zero, since the readout ray is the second coordinate up to relabeling and its Busemann value cancels the length. Choose $B=\mathbb Z/3$, $f=1$, and $k(b)$ the answer to “is $b=0$?”. Before addition the two inputs $2,1$ agree. After addition they differ. Thus displacement is positive and the AAC order fails, for any $g$. [Blind.lean](lean/V87/Blind.lean) proves this whenever $0,-c,v$ are distinct, for the constant offset $c$. The scalar defect discards a change of partition that the gate detects. This is a counterexample to extending our full-output equivalence indiscriminately.
