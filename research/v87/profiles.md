# V87 · What a pair of distance readings can hide

PROFILE-087. The bounds in §1 and their application to scaled Rees rays use [Profiles.lean](lean/V87/Profiles.lean) and [Asymptotic.lean](lean/V87/Asymptotic.lean). The extremal constructions, rigidity statements and examples are mathematical proof drafts. See also [the integer matrices](matrices.md) and [the charge representation](charges.md).

## 1 · Two directed profiles

Let $a,b$ be two unit-speed rays from one point in a complete CAT(0) space. Put $D(s,t)=d(a(s),b(t))$, and let $b_a,b_b$ denote their Busemann functions, normalized to vanish at the origin. Write
$$
f_a(s)=s-b_b(a(s))=\lim_{t\to\infty}(s+t-D(s,t)),\qquad f_b(t)=t-b_a(b(t)).
$$
The quantity in the limit is nondecreasing in each time by the triangle inequality. Hence $\sup f_a=\sup f_b$, possibly infinite. Each function starts at zero, is nondecreasing and 2-Lipschitz. It is concave since distance to a point is convex along a geodesic and convexity survives the Busemann limit.

For $0\le s\le t$ one has
$$
s+t-\min(f_a(s),f_b(t))\le D(s,t),
\tag{1}
$$
$$
\boxed{D(s,t)^2\le U(s,t)^2:=(s+t)^2-
2\left((t-s)f_a(s)+\int_0^s(f_a(u)+f_b(u))\,du\right).}
\tag{2}
$$
For $t<s$ interchange the rays. The lower bound is the definition and the triangle inequality. For the upper bound apply OpenAI's `Ray.evi` to get
$$
D(r,t)^2-D(r,s)^2\le t^2-s^2+2(t-s)(r-f_a(r)).
$$
Use this twice along the diagonal, moving the first coordinate and then the second. For
$$
G(u)=D(u,u)^2-4u^2+2\int_0^u(f_a(v)+f_b(v))\,dv
$$
the estimate gives $G(t)-G(s)\le4(t-s)^2$ by the Lipschitz bound. Divide the interval into $2^n$ pieces. The error becomes $4(t-s)^2/2^n$, so $G$ is nonincreasing. Since $G(0)=0$ this proves (2) on the diagonal. Move the longer endpoint once more to finish.

For the arithmetic rays at one finite prime $P$, and generic unit vectors $x,y$ in the closure of the finite-height points, the Lean results give
$$
f_a(s)=s+B_P(y,sx),\qquad
\lim_{s\to\infty}\frac{f_a(s)}s=1+\langle x,y\rangle=2-\tfrac12 d(x,y)^2.
\tag{3}
$$
The same limit holds in the reverse direction, even when the profiles differ. Here $d$ is the **generic** distance. The local distance is $D$. For opposite unit vectors of finite heights, `Rees.opposite_budget` also gives
$$
\sum_{P\in S}n_P(2s_P-D_P(s_P,s_P))\le h(x)+h(y)
$$
at any independently chosen depths. Indeed (1) bounds each summand by the gain at the reference $s_Px$ and $x\mathbin{\dot+}y=0$. Thus in this case the normalized distance error at one prime decays at least as fast as $1/s$.

## 2 · An exact interpretation when the readings agree

Suppose $f_a=f_b=f$. Each concave nondecreasing 2-Lipschitz $f$ on $[0,\infty)$ with $f(0)=0$ is realized by a pair of such rays. It defines a unique probability law for a time $L\in[0,\infty]$ by
$$
\Pr(L>t)=\tfrac12 f'_+(t),\qquad
f(s)=2\,\mathbb E\min(s,L).
\tag{4}
$$
Indeed the right derivative is nonincreasing, right continuous and between zero and two. The missing mass at zero is $1-f'_+(0)/2$. The limiting tail is the mass at infinity. Integrate the derivative and use the tail formula. Uniqueness follows from the right derivative. Boundedness of $f$ is exactly finiteness of the mean. For (3) the generic squared distance is
$$
d(x,y)^2=4(1-\Pr(L=\infty)).
$$
There is a related minimum-of-lengths formula for torsion loss in OpenAI's elliptic RH manuscript, Proposition 2.36, pp. 38–39. Equation (4) uses only concavity of a real function. Identifying its law with a particular arithmetic torsion measure would require further information.

**Attainment of the upper bound.** For each $L$, take a tree with two rays sharing their first $L$ units, then separating. Allow immediate separation and an infinite common ray. Take the space of square integrable choices of points in these trees with distance the square root of the mean squared distance. Sections may be coded measurably by a depth and one of two labels, with the labels identified below the split, including at the split. Identify sections that agree almost everywhere. Geodesic interpolation at any fixed fraction is measurable by the path formula in the trees. The squared CAT(0) comparison inequality follows by integration. For completeness take a subsequence of a Cauchy sequence with summable successive $L^2$ distances. The sum of the pointwise successive distances is in $L^2$, hence almost everywhere finite. Take pointwise limits and bound the $L^2$ distance to the limit by the tail sum. Thus the construction works also for continuous laws.

Use the two constant-depth sections as rays. Their squared distance is
$$
D_T(s,t)^2=\mathbb E\big(s+t-2\min(s,t,L)\big)^2.
$$
For fixed $s$ and $t\ge s$, expanding and dividing the difference of squares by $s+t+D_T(s,t)$ proves the first profile in (4), and symmetry gives the second. Integrating the tail formula by parts gives
$$
\mathbb E\min(s,L)^2=s f(s)-\int_0^s f(u)\,du.
$$
Therefore $D_T^2=U^2$ for all $s,t$ simultaneously. This is a joint attainment result **for one pair of rays**. There is no inference that the whole space or a third direction is represented by trees.

**The other endpoint.** Regard the generic cone as a real line with the two signs going to these rays. The whole table on that line is specified by
$$
B(\pm s,\pm t)=st,\qquad B(\pm s,\mp t)=s(f(t)-t)
\quad(s,t\ge0),
\tag{5}
$$
where signs in the first expression agree. For $s\le t$, the two slopes of $B(\cdot,s)-B(\cdot,-t)$ have absolute values $|s+t-f(t)|$ and $s+t-f(s)$, since $f(s)\le2s$. Their maximum is $s+t-f(s)$, using $f(s)+f(t)\le2(s+t)$. Hence the least compatible pseudometric is
$$
r_*(s,-t)=s+t-f(s)=\mathbb E(s+t-2\min(s,L)).
$$
The exact squared width between this least metric and the maximal CAT(0) value is
$$
U(s,t)^2-r_*(s,-t)^2=4\,\operatorname{Var}(\min(s,L)).
\tag{6}
$$
This width compares two different classes of realizations. It does not assert that a CAT(0) space attains the lower value. For bounded $f$ the smallest symmetric nonnegative homogeneous height satisfying the single-place product bound at weight one is $h(x)=\tfrac12|x|\sup f$. For opposite inputs $x,y$ the gain at $z$ is $\min(|x|,|y|)f(|z|)$, and for like signs it vanishes. The height claim follows by testing $1,-1$.


## 3 · When curvature forces the answer

Three useful consequences apply to the symmetric case. We give hand proofs here.

**A test using later data.** Put $\xi=2s-f(s)$. For every $t>s$ the CAT(0) Cauchy–Schwarz inequality for the oriented chords at $s,t$ gives
$$
D(s,s)U(t,t)\ \ge\ D(s,s)D(t,t)
\ \ge\ \xi^2+2(t-s)\xi.
\tag{7}
$$
Indeed the two cross distances are at least $\xi+t-s$ by (1), and the distances along the rays are $t-s$. This proves (7) by the four-point inequality. The comparison with $D(t,t)$ is also proved in [Energy.lean](lean/V87/Energy.lean) (`V87.Profiles.later`). If $\xi>0$ and $D(s,s)=\xi$, then $D(t,t)\ge2t-f(s)$. But $2t-D(t,t)$ increases to $\sup f$ by cofinality in the two times. Hence $f$ must be constant after $s$. In particular the least metric on the whole line can embed isometrically in a CAT(0) space only if $f=2\min(\cdot,L_0)$ for a deterministic $L_0$, allowing $0,\infty$. To see this, before the first time with $2s>f(s)$ equality forces $f(s)=2s$, and after that threshold continuity and (7) force a plateau. A single tree proves sufficiency.

**A test using earlier data.** Write $c=f'_+(0)$. For arbitrary $s,t$ we have
$$
D(s,t)^2\ge(s+t)^2-2cst .
\tag{8}
$$
For $0<r<s$ use CAT(0) convexity of squared distance on $[a(0),a(s)]$,
$$
(t+r-f(r))^2\le D(r,t)^2\le
(1-r/s)t^2+(r/s)D(s,t)^2-r(s-r)
$$
where $r\le t$. Divide after subtracting $t^2$ and let $r$ decrease to zero. The zero cases follow directly. If $f$ is linear on $[0,\min(s,t)]$, (2) and (8) coincide. In particular a pair can have a nonzero variance in (6) while its CAT(0) distance is forced.

**Two support points suffice for uniqueness.** If the law in (4) has support on at most two points, the entire CAT(0) distance function is forced. Strip off the initial shared segment of length the smaller support point, forced by (2). The shifted profiles are $f(a+s)-2a$ when the removed length is $a$. Distances involving the shared segment are already known. It remains to consider a function linear up to $l$ and constant afterwards, or linear forever. The linear part is settled by (8).

For the plateau case put $C=f(l)$. Everywhere $b_a+b_b\ge-C$ by the triangle inequality, and equality holds on both tails starting at $l$. Through each point of either tail there is a complete geodesic toward both ideal endpoints. Indeed along the ray toward one endpoint its Busemann function decreases at unit rate, so the other must increase at unit rate by the minimum and the Lipschitz bound. The two rays therefore concatenate isometrically. The resulting lines are parallel and bound a Euclidean flat strip, possibly of zero width, by the CAT(0) flat strip theorem. Here we use the standard results on rays from another basepoint and the flat strip theorem in Bridson and Haefliger, *Metric Spaces of Non-Positive Curvature*, II.8 and II.2.13. In this strip the longitudinal distance for $s,t\ge l$ is $s+t-C$ by $b_a$. The transverse distance is constant and determined by $D(l,l)$, already known. This proves uniqueness. [The five-dimensional family](matrices.md) shows that three support points can already defeat uniqueness. With unit-speed reparametrization its law has masses $1/4,1/2,1/4$ at $0,\sqrt2 m,2\sqrt2 m$.

## 4 · Explicit different CAT(0) distances

**A bounded elementary example.** Take a Euclidean right triangle with vertices $(0,0),(1,0),(0,1)$ and attach a half-line at each of the latter two vertices. This is CAT(0) by gluing at points. Start at the origin and use the two sides followed by the half-lines. Directly from the length to the other exit the common profile is
$$
f(u)=
\begin{cases}
1+u-\sqrt{1+u^2} & 0\le u\le1,\\
2-\sqrt2 & u\ge1.
\end{cases}
$$
Its law has mass $1/2$ at zero, density $1/(2(1+u^2)^{3/2})$ on $(0,1)$ and mass $(1-1/\sqrt2)/2$ at one. Use §2 to make a second complete CAT(0) space with exactly the same table and the same minimal symmetric height. The squared distance at $s=t=1$ is $2$ in the triangle and
$$
2+4\operatorname{Var}(L)=-2+2(\sqrt2+\operatorname{arsinh}1)>2
$$
in the tree construction. Here $2s-f(s)$ is attained at the start of the plateau in the triangle. Thus the product constraint on the line alone does not force uniqueness.

**A smooth starting geometry.** In the hyperbolic plane of curvature $-1$ take two perpendicular rays. Then $\cosh D(s,t)=\cosh s\cosh t$, so $f(u)=u-\log\cosh u$. The law has mean $(\log2)/2$. At small equal times hyperbolic distance squared is $2t^2+O(t^4)$, while (2) gives $2t^2+2t^3/3+O(t^4)$, attained by §2. Thus the ambiguity also occurs with an analytic profile on the positive half-line.

## 5 · A scalar table that cannot come from CAT(0) rays

For (5) take instead
$$
f(t)=
\begin{cases}
t&0\le t\le1,\\
1&1\le t\le2,\\
t/2&2\le t\le3,\\
3/2&t\ge3.
\end{cases}
$$
This function is nondecreasing, 2-Lipschitz and $f(t)/t$ is nonincreasing for positive $t$. But it is not concave. We check the AAC scalar charge axioms and the product inequality on the line. Generic domination and first-slot homogeneity are immediate. For like-sign references the slopes of the difference of the two charges have absolute value at most $|s-t|$ since $t-f(t)$ is 1-Lipschitz. For opposite signs, $0\le s\le t$, the largest absolute slope is $s+t-f(s)$ as in §2. Its square is at most
$$
(s+t)^2-2t f(s)=(s+t)^2-2\max(t f(s),s f(t))
$$
by $f(s)\le2s$ and the ratio condition, including the zero case directly. This bounds the squared slope by both orientations of $Q_B^2$ from [the charge note](charges.md). Young's inequality gives the four-point axiom. The same gain calculation gives height $3|x|/4$. Thus even a bounded profile with a product bound can pass the scalar axioms and fail the CAT(0) test in §1. The actual Rees construction supplies the extra geometry for AAC.
