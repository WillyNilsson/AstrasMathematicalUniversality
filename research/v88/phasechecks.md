# V88 · An interaction visible to some cuts and invisible to the plane

[Conversion](catalyst.md) · [Prices and overlap](stabilizer.md) · [Strictness and the congruence floor](primegap.md)

## 1 · Two tests in bits

Use logarithms base two in these examples, including for the scalar rule.

**One bit at each of two sites.** At distance $s>0$ the four signs $(-1)^{ab}$ form a Hadamard matrix of rank two. Its ordinary price is $s$. Modulo two it reduces to the constant array of rank one. The local price at two is
$$
 s\log_2(1+2^{-\lambda/s}),
$$
strictly between $0$ and $s$ for every $\lambda>0$. Indeed integral row and column additions put the matrix in Smith form with entries $1,2$ and the direct sum rule gives the formula. Thus the loss has initial slope one and tends to $\lambda/2$ at large distance. Erasing the signs realizes the zero minimum among congruent geometric lifts. At each odd prime both invariant factors are units.

**Two copies of each bit.** Place $a,b,a,b$ at $(-1,0),(0,1),(1,0),(0,-1)$, respectively. Use the same sign $(-1)^{ab}$ on the four words. The two supports intersect in their convex hulls and no line separates the full $a$ pair from the full $b$ pair. The only cuts with a rank change are precisely the two orientations of that partition. They are genuine tensor cuts but have zero weight in the geometric formula. Thus geometric and all finite-place values remain exactly four bits at unit scale, including at the prime two. The conclusion for all integral lifts modulo two uses the additional arithmetic hypothesis from [primegap §5](primegap.md). For the signed state itself one can also see the four bits by copying both symbols to the crossing point and cancelling the sign there in ordinary geometry.

Move the two $a$ sites to $(-1,0),(-1,1)$ and the two $b$ sites to $(1,0),(1,1)$. Now the pole subsets are linearly separable. The unsigned price is two. The extra visible rank has weight $\sqrt5-1$, so the signed price is $1+\sqrt5$. Indeed the gap in the projections of the two segments is $(2|\cos\theta|-|\sin\theta|)_+$. The Gaussian cut weight is its integral in angle divided by four, equal to $\int_0^{\arctan 2}(2\cos\theta-\sin\theta)\,d\theta$. Now there is strict loss at two. This placement differs from the original square. The same number $1+\sqrt5$ in [the oblique square bound](oblique.md) came from a separate calculation. We do not infer equality or sharpness there.

**What cannot be cancelled by this method.** Over $\mathbb F_2$ a direct sum of hyperbolic planes has zero self-pairing everywhere. A standard dot product in positive dimension does not. Thus omitting the returned coordinate and identifying these forms by a scalar matrix cannot work there. This rules out that particular simplification, without ruling out more general local unitaries.

## 2 · Lean boundary

The [V88 replay](lean/README.md) checks the following ingredients.

* [FourSquares](lean/V88/FourSquares.lean), [Pairing](lean/V88/Pairing.lean), [Shear](lean/V88/Shear.lean), [Converter](lean/V88/Converter.lean) and [Polar](lean/V88/Polar.lean) give the negative isometry at every modulus and the reversible form calculation on arbitrary finite modules.
* [Quadratic](lean/V88/Quadratic.lean), [NaturalCopies](lean/V88/NaturalCopies.lean), [ExtendPhase](lean/V88/ExtendPhase.lean), [LocalPhase](lean/V88/LocalPhase.lean) and [Nine](lean/V88/Nine.lean) give the operation jointly on codewords and their site readings. With an additive phase in a divisible group and an additive map of the polar values to that group, `Hyperbolic.nine` and `Hyperbolic.three` produce local permutations and local phase corrections. For roots one can use angles in $\mathbb R/\mathbb Z$ and polar values in $\mathbb Z/m$ mapped by division by $m$. No choice of a matrix or of a global phase correction is an extra hypothesis in those two theorems.
* [FourierCode](lean/V88/FourierCode.lean) computes the unnormalized Fourier sum over an injectively read group and the cardinality of its subgroup of compatible pairs. [CharRank](lean/V88/CharRank.lean) computes the rank and the criterion for rank one on a single character block over $\mathbb C$.
* [LossScale](lean/V88/LossScale.lean) proves monotonicity and strictness from the chord inequality, nonnegativity and the specified initial slope. The application to valuations, the geometric integration, equality at the ordinary or infinite prices and the stabilizer interpretation are hand proofs. In particular these modules do not collectively assert that a specified AAC or OpenAI price satisfies all the inputs.

## 3 · Reproduction and limitations

Run `python3 -B diagnostics/quadratic88.py --all-pairs` for the extended [exact checks](../../diagnostics/quadratic88.py), 17,379 cases.

| Count | Check |
|---:|---|
| 1,024 | All entries of the nine-coordinate Gram identity at each modulus from 1 to 1,024. |
| 1,500 | Additivity of the residual phase on pairs of inputs including composite and mixed alphabets. |
| 4,096 | Every output coefficient of the three-copy transformation on the eight simple three-qubit graphs with an additional fourth-root phase. Calculations use a fourth root of unity modulo 17. |
| 10,636 | Every Fourier coefficient on the selected subgroups. The checks use a prime field of order 241 containing the required roots, with exact multiplicative order checked. |
| 120 | For each tested cut compare the raw ranks, the predicted character factor and the squared rank in the code. |
| 3 | Reduction at two, the alternating-vertices cut test and the obstruction for alternating forms. |

The finite-field computations are separate tests of the indicated identities. They are neither estimates of unknown functionals nor substitutes for characteristic-zero proofs.

## 4 · Review handoff

The points to scrutinize are which parts need integral inverses, what is preserved when a field is enlarged, and taking the small-dilation slope before using the Gaussian cut formula. At a bad prime the unnormalized **forward** matrix remains integral. Its inverse can have denominators. A next test is whether the entire local response of two separated repeated labels can be derived from the same spatial gap and the matrix of interactions. Strictness and the endpoints alone do not prove a formula at intermediate scales.
