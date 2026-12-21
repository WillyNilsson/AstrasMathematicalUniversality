# V88 · One geometry for all the correlation tests

**Status.** Hand theorem for review. We use [the two-error bound at one price](individual.md) in the case of only ordinary error, together with [ATG Theorem 8.3's averaging trick][atg]. There are two statements. The first is universal over modular choices on a number field. The second constructs an extension to complex inputs. We make no universality claim about arbitrary ordinary complex geometries.

## 1 · Single embedding

Fix a modular flat $F$ over a number field $K$. Fix a finite nonempty plane support $S$ of half perimeter $\Delta$, an embedding $\iota:K\to\mathbb C$, a nonzero $K$-array $X$, and **the unsigned tensor of a finite abelian subgroup code** $Y$ in the same format as in [individual §1](individual.md). Write
$$
 \gamma=\frac{|\langle\iota X,Y\rangle|}{\|\iota X\|_2\|Y\|_2}.
$$
If $\gamma>0$, then
$$
 \boxed{F(X)+\Delta\log(\gamma^{-2})\ge w(Y).}
\tag{1}
$$
This holds for the **same $F$** for every choice, including each embedding separately and all code alphabets, positions and inputs. There is no height factor. The coefficient is sharp for a common label on $S$, by retaining just $s$ out of $d$ diagonal entries. The squared cosine is $s/d$ and the drop is $\Delta\log(d/s)$.

First observe that the ordinary-error part of [individual (4)](individual.md) suffices even with a small bound at **one** infinite place. More precisely, suppose $Z$ is given and $L=Y-Z$, where $0<\|L\|_{2,\iota}/\|Y\|_2=\epsilon$, and $\log_2(1+3\epsilon)<a<1$. Multiply $Z$ by a scalar $c\in K^\times$ very near one at $\iota$ and very near zero at every other infinite place, by weak approximation, using one representative per conjugate pair. Set $Z'=cZ$, $L'=Y-Z'$. At $\iota$ take radius $2$, giving $e_\iota<0$ with uniform slack in [individual (5)](individual.md). At each other place first choose radius $r>1$ sufficiently close to one. In the limit $c\to0$, $e_z=(1-a)\log r$, arbitrarily small. Then choose $c$ to make the weighted average negative. This is the $G=0$ test. Any estimates on $F(L')$ below use the ordinary sum with $Y$ and $Z'$, so no estimate for $c$ at finite primes is required. The argument works also at zero error with any $a>0$.

## 2 · Averaging over the code

Let $A=\prod_j A_j$. First enlarge $K$ to contain the roots of unity needed for the characters of $A$ and prolong the embedding. Any chosen modular $F$ extends to this number field with the same metric and all old values by [the AAC extension](lean/V88/Ground.lean) and [the modular correspondence](modular.md). In fact the extension equality on integer arrays fixes the wire metric, and clearing denominators fixes all old field values. No algebraic extension of an archimedean norm is being used in this step.

Choose a uniform member of the annihilator $C^\perp$ and multiply coordinates by the corresponding character. This is a product of pointwise diagonal maps. Next add a uniform element of $C$ to the symbol tuple. This is a product of local permutations. Both preserve the Frobenius norm at $\iota$ and the value of $F$. Averaging the first step kills entries outside $C$ by character orthogonality. Averaging the second step makes the surviving entries constant on $C$. Thus the mean operator is orthogonal projection onto the line of $Y$. This also works for an affine coset by conjugating by translations. Arbitrary signs on $Y$ would require a separate projection argument.

Use the same construction for $X^b,Y^b$. Scale $X^b$ to have projection $Y^b$. This uses the inverse of the nonzero average coefficient on $C^b$, an element of the number field. Each sample has norm $\gamma^{-b}\|Y\|_2^b$. For fixed $0<\epsilon<1/3$, the average $Z$ of $m=\lceil\epsilon^{-2}\gamma^{-2b}\rceil$ independent samples has some realization with
$$
 \|Y^b-Z\|_{2,\iota}\le\epsilon\|Y\|_2^b,\qquad
 F(Z)\le bF(X)+\Delta\log m .
$$
Indeed the mean squared error is the one-sample variance divided by $m$. If (1) failed, $F(Z)\le bw(Y)-b\eta$ for a fixed $\eta>0$ and all large $b$. At width zero (1) is immediate. Otherwise take $a$ as in §1 independent of $b$. By [ATG Theorem A.1][code] the ordinary price of $Y^b$ is $bw(Y)$. Therefore the adjusted $L'=Y^b-cZ$ satisfies
$$
 F(L')\le bw(Y)+\Delta\log2 .
$$
In (3) of [individual](individual.md) the share of $Z'$ is at least $1-a$, and binary entropy is at most $\log 2$. The upper bound is at most $bw(Y)-(1-a)b\eta+2\Delta\log2$, contradicting (4). This proves (1).

## 3 · One extension to complex coefficients

Choose the inclusion of $K$ in $\mathbb C$. Extend the prescribed modular flat along an increasing sequence of number fields inside the algebraic numbers with that union, using [Trace.extend](lean/V88/Ground.lean). This gives one compatible geometry $\widetilde F$ on the algebraic numbers. Every finite list is contained in some stage, so (1) holds there. In particular any earlier algebraic input can be put in a field containing its roots of unity for §2.

There exists one ordinary complex flat $F_\mathbb C$ extending $\widetilde F$ for which (1) holds simultaneously **for every complex $X$**, at its given entries. To see this, specialize finite lists of complex numbers to algebraic numbers, fixing all algebraic entries, preserving any prescribed finite list of field identities and nonvanishings, and approaching the listed numbers in the usual complex topology.

Here are details on these specializations. For the field generated by the list over $\overline{\mathbb Q}$ choose a finite transcendence basis and a primitive element for the resulting finite separable extension. Write every listed element as a rational expression in those generators. Its nonzero denominators, the leading coefficient of the primitive equation and the discriminant are nonzero at the original point. Near the point, continue the chosen simple root by the complex implicit function theorem. Specialize the transcendence coordinates to nearby algebraic numbers. The continued root is algebraic. Identities persist after reduction modulo the primitive equation, clearing the finitely many denominators involved. The selected nonvanishings persist by continuity. If the list is already algebraic nothing is moved.

Use the directed set of finite lists of arrays, identities, maps and desired accuracies, with accuracies tending to zero. Take a common accumulation subnet, or a cofinal ultrafilter. Each fixed nonzero tensor value stays in a compact interval determined by its format and positions by supplying all legs from one point. Assign any value in that interval to a coordinate until its data are included. Keep zero flagged separately. All finite algebraic tests of product, direct sum, local restrictions including given matrices, regrouping and the wire values hold eventually and pass to the limit. The cosine at positive overlap converges by construction. Thus the limit is one genuine flat with (1). Its restriction to real coefficients works on real inputs as well. This gives a point mass for [the planar simultaneous tests in ATG Corollary 8.4][atg], for these choices of extension, with (1) also on abelian codes. We do not assume coefficient continuity of an ordinary spectral functional.

If the starting $F$ is homogeneous, a homogeneous complex extension with (1) can also be taken. Use the positive-dilation limit on the resulting ordinary flat as in [ETG Lemma 5.1][etg]. Divide (1) at dilation $t$ by $t$. Both $\Delta$ and $w$ scale by $t$ and the cosine stays fixed. All original $K$-values are retained. For arbitrary starting $F$, the preceding construction already keeps its exact values without this last step.

## 4 · Why this comparison is stronger in a specific sense

A pointwise upper envelope passing (1) need not supply one member passing every test. An average may pass even if some individual members fail. The argument above uses the arithmetic minorant to obtain the actual single-price estimate before averaging **matrices**. The averaging in §2 never changes the chosen price. The result remains restricted to the indicated arithmetic inputs and to the constructed extensions. In particular it leaves open the geometric question for arbitrary rational preflats in [oblique](oblique.md).

[atg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=31
[code]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf#page=92
[etg]: https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf#page=23
