# V88 · The shared upper bound on the line

[Coordinates and claim](contacts.md) · [Realizing local data](contactlattice.md) · [Completing the profiles](contactfull.md)

This is the classical marked-line part of the argument. See [OpenAI, *The abc conjecture*][oa], §1.1 and the discussion of Elkies, Langevin, Granville and van Frankenhuijsen in §1. The proof here specifies exactly which input suffices. We claim no priority for this reduction.

## 1 · Two alternative inputs

Keep $K$ fixed. For any finite list $I$ of distinct closed points, put $r=\sum_{i\in I}d_i$. We need
$$
 \sum_{i\in I}T_i(P)\ \ge\ (r-2-\eta)h(P)-O_{K,I,\eta}(1)
 \qquad(\eta>0).
 \tag{3}
$$
This is automatic for $r\le2$. Otherwise [OpenAI Theorem B][oa] applied to $\prod F_i$ gives (3) directly. At each finite prime, the product of locally primitive forms is primitive by reduction to the polynomial ring over the residue field. Thus the product counts the union, with weight $b_v$, while the sum on the left counts each form hit. The theorem's error depending on field and coefficients is bounded for our fixed data.

Alternatively take [AAC `Theorems.abc_numberField`][aac]. Divide the relative height and the entire inequality by $d=[K:\mathbb Q]$. Take the smallest permitted $S$. For $x\ne0,1$, either $x$ or $1-x$ fails to be a unit exactly at the reductions of $(x:1)$ to $0,1,\infty$. These three points are distinct at every prime. In our conventions this reads
$$
 h(Q)\le(1+\varepsilon)(T_0(Q)+T_1(Q)+T_\infty(Q))+O_{K,\varepsilon}(1).
 \tag{4}
$$
The following argument from (4) uses no estimate uniform in $K$, in the marks or in $\varepsilon$.

## 2 · An explicit Belyi reduction

Choose a rational map $f$ carrying all geometric marks into $0,1,\infty$, with all branch values there. Here is a construction over $\mathbb Q$.

1. Enlarge the finite set of geometric marks to its full Galois orbit over $\mathbb Q$ and add $\infty$. If there are $k>0$ nonrational members, apply the monic polynomial with precisely these $k$ roots. It has rational coefficients. Retain the images of the set and add all critical values. The new set is Galois stable and has at most $k-1$ nonrational members by the degree of the derivative.
2. Repeat until all members are rational. Add $0,1,\infty$. If any other point remains, first permute $0,1,\infty$ by a fractional linear transformation taking that point to $t=a/(a+b)\in(0,1)$ for integers $a,b>0$. Apply
$$
 u\longmapsto\frac{u^a(1-u)^b}{t^a(1-t)^b}.
$$
The derivative off zero and one vanishes only at $t$. The images of $0,1,t,\infty$ lie in the three standard points and include all three. Thus the set becomes strictly smaller and contains all new critical values. Continue to three points.

The composite has the desired property since each step also tracks every earlier branch value. Write $D=\deg f$. The three fibers contain $3D$ geometric points counted with multiplicity. Their total excess multiplicity is $2D-2$ by Riemann–Hurwitz in characteristic zero. The union therefore has $D+2$ distinct points. Apart from our marks this leaves forms over $K$ of total degree $D+2-r$.

Choose two relatively prime homogeneous coordinates for $f$ of degree $D$. Then
$$
 h(f(P))=D h(P)+O_f(1).
$$
Indeed, the ratio of the maximum output norm to the $D$th power of the input norm is positive and bounded above and below by compactness at each place. The ratio equals one away from the finite set of bad coefficients and resultant primes, using integral equations. Away from this and finitely many factorization primes the reduction is one of the three target marks precisely when a factor in the three fibers vanishes. The exceptional primes cost a bounded amount in a **truncated** count, regardless of high orders there. Each extra form of degree $s$ contributes at most $s h(P)+O(1)$ by the product formula. Apply (4) to obtain
$$
 \sum_{i\in I}T_i(P)
 \ge \left(\frac{D}{1+\varepsilon}-(D+2-r)\right)h(P)-O(1).
$$
Here we omit the finitely many rational preimages of the three marks, absorbing their heights in the constant wherever the input is defined. Taking $D\varepsilon/(1+\varepsilon)<\eta$ gives (3).

## 3 · Why the upper bound is necessary

Equation (2) of [the statement](contacts.md) and the archimedean lower bounds imply in any limit that $\delta_i\ge\sum_{v\in S}\alpha_{i,v}$ for each finite $S$. At a fixed finite place replacing $k$ by $(k-1)_+$ costs at most $b_v$. All local limits are nonnegative, and continuity off a root implies zero normalized contact. Nonnegative $T_i$ give the degree caps. Applying (3) to every finite list gives $\sum_i\delta_i\le2$.

Conversely, if (4) fails at some $\varepsilon>0$, there are points of height tending to infinity with $\sum_{0,1,\infty}T_i/h\le1/(1+\varepsilon)$. Pass to a diagonal subsequence. There are countably many coordinates, the local projective lines are compact, and (2) and the product formula bound each real coordinate separately up to a vanishing error. The three deficits alone then have total greater than two. Thus the asserted upper bound on **all actual profiles** implies (4). Over $\mathbb Q$ the three-term large-height equivalence for positive coprime sums is also checked in [Lean](lean/V88/ContactTriangle.lean).

[oa]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/The-abc-conjecture-December-11-2026/paper.pdf
[aac]: https://github.com/lsernau/abc-lean/blob/6b1a33c1a32933e35fb9584b09ac00f74f4eea16/src/Theorems/AbcNumberField.lean#L21-L38
