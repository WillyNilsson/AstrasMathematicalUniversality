# V88 · Exact uniqueness, descent and a common input

[Optimal stability](threeviews.md) · [The inversion procedure](viewinverse.md) · [The two-list obstruction](viewlimit.md)

## 1 · What is invisible to quadratic maps?

Fix finitely many quadratic maps over $K$ with associated involutions $p_i$ in $\mathrm{PGL}_2(K)$. A difference $s$ of two finite-mass deficit lists is invisible on every output exactly when
$$
 s(p_i x)=-s(x)\qquad\text{for all }i,x .
 \tag{17}
$$
This follows by summing on each fiber. A point fixed by $p_i$ must have zero difference. A nonzero value forces equal absolute values throughout its orbit under the generated group $\Gamma$. Summability forces this orbit to be finite.

Here is a full criterion for exact ambiguity of global lists. The arithmetic realization of the indicated examples uses the [profile theorem](contacts.md).

* For **infinite** $\Gamma$, a finite orbit has at most two members, since a fractional linear map fixing three points is the identity. More explicitly the action on any invariant finite set of at least three points embeds $\Gamma$ into a finite symmetric group. Equation (17) thus requires a pair exchanged by every involution. This pair is unique if it exists, since the union of two distinct pairs would be too large. It is Galois stable. A nonzero invariant signed difference on it exists exactly when both points are individually $K$-rational. Conjugate points would be forced to have both equal and opposite values. Conversely, unit masses on the two rational members give the ambiguity.
* For **finite** $\Gamma$, invisibility of a nonzero difference requires every identity word in the generators to have even length. Equivalently a character $\Gamma\to\{\pm1\}$ must send every generator to $-1$. Conversely, if this holds, choose a $K$-rational point with trivial stabilizer by avoiding the fixed points of the finitely many nonidentity maps. Put equal positive mass on the even half of its orbit in one profile and on the odd half in the other, normalizing each to total one. This satisfies (17). For a specific orbit the additional condition is that the character be trivial on its stabilizer.

These criteria address global deficits. Prescribing identical local limiting positions and zero speeds for the two inputs in the examples ensures that the **full** output profiles also agree.

## 2 · Two explicit maps

Take $f_0,f_3$ from [the triple](threeviews.md). Their partners are $p(z)=1/z$ and $q(z)=3+1/(z-3)$. The composition $qp$ is represented by
$$
 \begin{pmatrix}-8&3\\-3&1\end{pmatrix}.
$$
Its determinant is one and its trace is $-7$, so the eigenvalues have different absolute values and the element has infinite projective order. Its only fixed points are
$$
 x_\pm=(3\pm\sqrt5)/2 .
$$
Each involution exchanges the two since $x_+x_-=1$ and $(x_+-3)(x_--3)=1$. They have the same images $3$ under $f_0$ and $-3$ under $f_3$.

Consequently over $\mathbb Q$ the two output deficit lists determine the input list exactly, but [without a uniform stability bound](viewlimit.md). Over $\mathbb Q(\sqrt5)$ the two unit point masses are distinct and invisible as a difference. Why is there no contradiction with [base extension](changes.md)? A sequence already defined over $\mathbb Q$ splits its mass at this degree-two mark equally across the two members. Only new inputs over the larger field can break that equality.

## 3 · When do several outputs come from one sequence?

For the three separated maps, given three **complete candidate output profiles**, there is a necessary and sufficient test under fixed-field abc. It may involve countably many checks.

1. Subtract the known ramification terms from the output measures, then use (16). Require a Galois-invariant nonnegative result supported on the algebraic points, with the individual caps and mass at most two. Apply (7) again and check **all** three global lists. The inverse alone solves the selected equations and need not check every unused observation.
2. At every place $v$ require a common preimage $z_v\in\mathbb P^1(K_v)$ for the three proposed positions. It is unique if it exists. If two distinct finite values $z,t$ had the same image for each center, every center $c$ would solve $(z-c)(t-c)=1$. A quadratic in $c$ cannot vanish at three distinct values. Infinity can coincide with a finite point at only one center. [Lean checks this over arbitrary fields](lean/V88/ThreePositions.lean).
3. At a transcendental position require all speeds to vanish. At an algebraic position at most its own mark $i$ can receive speed. If $l_{i,c}$ is the local degree there, and $j$ its image mark in the $c$th output, require that all the values $2\alpha^{(c)}_{j,v}/l_{i,c}$ agree, that all other output speeds vanish, and that the resulting nonnegative input speeds sum over $v$ to at most $\delta_i$ for each $i$.

Necessity follows by passing to a profile subsequence of any proposed common input, then applying (5). For sufficiency, realize the single reconstructed profile by [the completion argument](contactfull.md). All three outputs are then correct along that one sequence by the transformation law. The test says nothing about whether three separately supplied finite-height sequences are termwise images of one sequence.
