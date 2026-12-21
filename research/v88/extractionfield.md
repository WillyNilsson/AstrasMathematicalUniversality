# V88 · The coefficient field in binary extraction

**Status.** Hand adaptation for review. The [R1 statement in §5.8][r1] uses rational arrays. This note gives the changes to its **proof** for a number field, including the dependency on extension of spectral spaces. It is not a citation claiming that R1 states the broader result. The application to given laws over a number field is in [numberlaws](numberlaws.md).

## 1 · Statement used

Let $K$ be a number field and let $H$ be a homogeneous plane geometry over $K$ in the sense used in [completion](completion.md). Consider a nonzero $K$-array with a nonempty finite exterior at given positions and finitely many internal indices $(z_b,w_b)$, each with a common nonempty pair of alphabets $Z,W$ after padding. For lists $P_b$ of positions repeat both letters at all positions on that list with equality, retaining the exterior. Use $g$ for half perimeter after taking convex hull. Suppose for all nonempty finite lists
$$
 H(T[P])\ge s+\sum_b g(P_b)\log |W|.
\tag{1}
$$
For each $\zeta>0$ there is a positive integer $\nu$ and, at each $b$, a subset of $Z^\nu$ and a function on that subset to $W^\nu$, such that the contraction of $T^\nu$ summing over those first words with their prescribed second words is nonzero and has exterior value at least $\nu(s-\zeta)$. In particular the **contraction itself** has coefficients zero and one. Intermediate unrestricted operations act over $K$.

We follow the proof of [R1 Lemmas 5.21–5.26][r1] with masks and exterior coefficients initially in $K$. Here are details of the field-dependent steps and how the remaining implications use them. The real costs, positions and minimizations are unchanged. In these arguments zero arrays have exponential weight zero, and zero summands are discarded before taking logarithms.

## 2 · Ordinary extensions, masks and copying

Let $R$ be the convex hull of the exterior and $G=g(R)$. When $G=0$, take all lists to be the same singleton in $R$. This forces $s\le0$, and one nonzero entry gives a surviving slice. With no internal indices the claim is immediate. Otherwise take $G>0$.

**R1 Lemma 5.21.** Use exterior restrictions over $K$, arbitrary $K$-linear functionals at new sites and the internal maps of R1 Definition 5.20 with multipliers in $K$. Composition still substitutes prescriptions and multiplies the multipliers. For the upper-bound extension lemma start with the supremum of the weights after contraction against any priced product, normalized by that product's assigned exponential cost at width $G$. On the unit it is one by the hypothesis there. Each nonzero array has weight between one and its support size by projecting to a coordinate and decomposing into coordinates. Arbitrary nonzero scalars can be inserted or removed. Tensoring by an ordinary array supported in $R$ multiplies the weight by its given weight. All these assertions use field operations and real inequalities, with no order used on $K$.

The closed cone argument of Lemma 5.21 uses only translations by products, addition and positive real rescaling of these weights. The cone retains the multiplication equations against ordinary factors, which are linear in the unknown weight. For clarity, for a translation $L$ and a positive real $a$, normalize the partial sums of $\sum a^{-j} L^j f$ at the unit. Along unbounded denominators the limit satisfies $Lf'\ge af'$. With bounded denominators the tail tends to zero coordinatewise by the support bound, giving the opposite inequality. Each chosen inequality is a translation-stable closed subcone, so one can repeat for any finite list and use compactness on the normalized slice. The resulting simultaneous alternatives, tested at the unit and at rates converging to the translated unit value from both sides, give product equality. This proves the extension assertion over $K$ with exactly the same prescribed upper bounds. In particular the products with a priced factor obey its bound by absorbing that factor into the priced list.

On ordinary tensors the extension gives a spectral space over $K$. To see this without a signature convention, its values on each equality label are $b(S)\log l$ by powers and restriction in the alphabet. On any nonempty finite set, direct sums have precisely this width $b(S)$ by the count-of-words argument of [R2 Lemma 4.2][r4] with the common ordinary sum bound at $G$. At positive width exponentiation after division by $b(S)$ gives an ordinary spectral point. With zero width every distance there vanishes and all nonzero arrays have geometric value zero by movement to one site. Quotient by zero distances using the wire bound. This is the spectral space needed for the auxiliary sites below. It agrees with the given geometry throughout $R$.

**Copying estimate.** The proof of [R1 Lemma 5.5][copy] uses a set of **integer alphabet names** with no nonconstant solutions of $\sum_{i=1}^{k} b_i=k b_0$. The digit sphere and its size estimate do not involve the coefficients. To append one shared letter at a new site, the monomials enforcing $a+\sum b_i-kb_0=a'$ are evaluated and interpolated at distinct rational numbers. The same Vandermonde matrices are invertible in $K$. The lowest-degree condition $(a'-a)^2=0$ separates as a sum of exponents at the old sites and the new site on that equation. Adding constants makes the exponents nonnegative. Extraction of a lowest coefficient is valid over $K$, since the initial coefficient of a tensor power is the corresponding power and interpolation uses linearly many evaluations in the power. The logarithmic addition loss divided by that power tends to zero. The internal letter is untouched. Thus the bound by the mean-width increment and the inequalities for the internal copy costs $I_b$ in Lemma 5.21 are preserved. In particular for $P\subset P'$ the discrepancy $I_b(P)-g(P)$ is nonnegative and cannot increase on passing to $P'$.

**R1 Lemma 5.22.** The upper rate of arbitrary $K$-masks is at most the rate of binary masks. Take powers of a fixed contraction. At each internal index group the first words by their letter counts. The product of its mask coefficients is constant in $K$ on each group. Each grouped term is therefore a scalar times a binary-mask contraction. There are polynomially many groups for fixed alphabets, and the loss per copy tends to zero. Conversely binary masks are allowed over $K$. The remaining proof of Lemma 5.22 uses precisely this identity, the extension just checked, movement and compactness. In particular price $T$ at the supremal binary rate and price the internal copies on the full exterior list by $G\log m$ for size $m$. Contracted products expand into a sum over copied names of ordinary contractions tensored with coordinate vectors, giving the required price bound. This identifies the minimum $E(R)$ with the supremal binary rate. The finite net approximation of a minimizing tuple uses convexity at the **same coefficients** in two placements, which is available for $H$ over $K$. Strict minimality under a fixed decrease of total width follows by minimizing the sum of widths among minimizers and applying compactness as in R1.

## 3 · Auxiliary sites and the final recovery

**R1 Lemma 5.23** is a statement on real support functions of the minimizing tuple. No array coefficients appear. Keep its marked groups and segments.

**R1 Lemma 5.24.** The nontrivial geometric input needed for an ordinary extension on $R$ and the new sites is available for **every field** by [OpenAI ETG Corollary 3.4][geo] and [Theorem 4.3][cat]. Those results embed the ordinary spectral space above into a complete CAT(0) spectral space with all old prices fixed. In particular the old Euclidean straight segments stay geodesics. For a new point $u$ at distances $A,B$ from the ends of an old segment of length $d>0$, set $t=A/(A+B)$. The squared distance to its point at fraction $t$ is at most
$$
 (1-t)A^2+tB^2-t(1-t)d^2
   =t(1-t)((A+B)^2-d^2).
$$
This is exactly the estimate used there. The costs of the sizes $L,M,D_j$ are real logarithms of positive integers. The step from a forbidden price on the auxiliary tensor to an actual contraction is the contrapositive of the field version of Lemma 5.21. The three-letter functionals at the auxiliary sites supply coefficients $\eta_j$ in $K$. No passage to completions is used.

**R1 Lemma 5.25.** The slot activation identity subtracts, for each free slot name, the previous sum with that name excluded. It is an exact coefficient identity in $K$. For the excluded term the named slot is independent and can be supplied separately using the segment wires and the map with coefficients $\eta_j$ just obtained. No bound on those coefficients is used. The savings cover the ordinary sum over the excluded names. Copying names uses §2. Reordering the named slot to be first recovers the same tensor product with all the remaining independent slots. Thus the inequality of Lemma 5.25 holds over $K$.

**R1 Lemma 5.26.** In its notation choose the minimizing tuple, the marked groups and $\gamma_0>0$. For any $\epsilon>0$ set $c=G(1+\log |Z|)/\gamma_0$, $\delta=\epsilon/c$ and choose $q$ large enough for $\kappa=c/q$ to meet the strict-minimum condition of Lemma 5.22 for this $\delta$. The finite approximation gives $E(P)\le E(R)+\epsilon/(2q+1)$. Apply Lemma 5.24 with $e=E(R)-\kappa\delta$ and tolerance $\epsilon/(2q+1)$, taking $N=qn$ through arbitrarily large allowable powers. The savings cover $Gn\log|Z|$. Use (1) in the inequality of Lemma 5.25 and cancel the repeated second letters. After division by $n$ and passage to the limit this gives, with $b$ the number of internal indices,
$$
 s+q(e-\epsilon/(2q+1))
 \le(q+1)E(P)+(1+b)\epsilon\log|Z|.
$$
It follows that $s\le E(R)+(2+(1+b)\log|Z|)\epsilon$. Decrease $\epsilon$ to zero and use the binary rate characterization in §2. This proves the asserted field variant with the inputs above.

The copying step uses characteristic zero as written. Nothing here extends interpolation at rational evaluation points to a fixed finite field. The geometric extension and the copying restriction serve different roles.

[r1]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/measured-subspaces/section-5-8.md
[copy]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/measured-subspaces/section-5.md
[r4]: https://github.com/rodj6/everythingequation-site/blob/361fa632af6402bec0b3ab92c3d4679e59d677c3/content/research-editions/fixed-prime/section-4.md
[geo]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=15
[cat]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=21
