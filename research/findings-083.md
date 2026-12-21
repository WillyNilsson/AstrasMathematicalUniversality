# V83 · One nuisance parameter, maximal interaction order and a short representation

ORDER-083. One research round continuing V75 and V82. Draft for independent review. No priority claim or formal verification. The results concern the objective as a function of the measurement selected. They do not say that the hidden state has high-order physical interactions.

## A · Exact order on balanced reports

Use 2m uniform states, m=4r for r≥1. In a finite exponential family take a target score s and one nuisance score h. Both have entries ±1, with each of the four sign combinations occurring m/2 times. Thus the centered scores are orthogonal with unit variance. For a balanced first question selecting an m-set C let A and B be the averages of s and h on C. The other half has opposite means. The efficient target information after reporting and refitting is

    J(C) = min_u (A−uB)² = A² if B=0, and 0 otherwise.

The known-nuisance value A² has degree at most two. Define interaction order as the least degree of a real multilinear polynomial in the state membership bits of C agreeing on the whole balanced slice. Equivalently allow sums of arbitrary functions on at most that many bits. The V82 affine graph form is included at order two. Every function on the slice has order at most m since products on m specified bits pick out individual m-sets. If complement symmetry is required, average the expression over the two orientations.

**Claim. J has order exactly m.** Pair each (+,+) with a (−,−), and each (−,+) with a (+,−). Write the h-positive target signs as b_i, half positive and half negative. On the cube selecting one member of each pair the signs x_i of the selected h entries are independent switches. Each state membership bit is affine in a switch. Then

    J(x) = 1_{Σ x_i = 0} (Σ b_i x_i / m)².

The alternating sum with signs ∏ x_i vanishes for degree below m. On the middle layer that product is constant (−1)^(m/2). Uniformly on the layer E[x_i x_j]=−1/(m−1) for i≠j by squaring the zero sum. Since Σ b_i=0 the mean square in the display is 1/(m−1). The alternating sum is therefore (−1)^(m/2) C(m,m/2)/(m−1), nonzero. All allowed sign tables are equivalent by permutation.

## B · A quantitative lower bound beyond exact equality

Use a different pairing of the same population. Reserve 2r positive target states, r of each nuisance sign, always selected. Reserve 2r negative target states in the same proportions, always excluded. Pair the remainder by equal target and opposite nuisance sign. Among these 2r pairs half have each target sign. Choose one state per pair. If r+z choices have negative nuisance sign, A=1/2 and B=−2z/m. Thus J on this cube is one quarter times the indicator of its middle layer.

Put l=floor(r/2), K=2l+2. Any polynomial of degree <K has uniform error at least 1/16 on this cube. Here is an elementary certificate. Average a polynomial over each layer. This yields a polynomial in z of no greater degree because the average of a switch monomial of size j is C(r+z,j)/C(2r,j) for zero-one switches. Use nodes

    T = {0, ±1, ±2, ±4, ..., ±2l}

where the positive even nodes are all 2j for 1≤j≤l. Let d_x=∏_{y in T except x}(x−y) and λ_x=d_0/d_x. Lagrange interpolation at these K+1 nodes, taking the leading coefficient, gives Σ λ_x p(x)=0 for degree <K. The center weight is one. Direct cancellation gives

    |λ_1| = (1/2) ∏_{j=1}^l (1−1/(4j²))^(−1) < 1,
    |λ_(2j)| = (l!)² / ((l−j)!(l+j)!(4j²−1)) ≤ 1/(4j²−1).

The first product before inversion exceeds 1/2 since 1/(4j²)<1/(4j²−1) and the latter sum telescopes to less than 1/2. Negative nodes have equal magnitudes. Thus Σ |λ| <4. Applying the contrast to the approximation error gives the claimed bound. K grows linearly with the state count.

**Rank and scale control.** Add a penalty γu² to the minimum, equivalently independent nuisance information γ. For γ=1/(4m²) the value on this cube is 1/[4(1+16z²)]. It differs from J by at most 1/68. The uniform error bound for degree <K remains at least 13/272. This removes the zero denominator at every finite size. The penalty decreases with size. For fixed γ>0 a different regime holds. Expand γ/(γ+B²) geometrically in (1−B²)/(1+γ). Keeping k terms and multiplying by A² has degree at most 2k and uniform error at most (1+γ)^(−k), independent of m. One cannot infer growing approximate order at fixed positive regularization from this example.

## C · Learning the short representation

Assume only the balanced orthogonal sign promise above and access to evaluations of J at chosen splits with absolute error strictly below 2/m². These are measurements of the population objective, not individual state replies or noisy samples of a hidden state. The code accepts values in units of 1/m². Rounding m²J to the nearest multiple of four is exact since the selected target sum is even. Take the nonnegative square root, called amplitude. It is zero when the nuisance sum is nonzero and otherwise the absolute target sum.

1. Sample uniform halves until the amplitude is positive. Nuisance balance has probability at least 1/(m+1) since the central term is largest among the m+1 hypergeometric probabilities. Conditional on it, the two selected positive-target counts in the nuisance classes are independent. Each has largest atom at r, at most 2/3 because each adjacent atom has ratio (r/(r+1))² ≥1/4 to the largest. Their sum has largest atom at most 2/3. Expected cost is at most 3(m+1).
2. Orient the unknown target so the selected sum a is positive. If a=2, swap a random inside state with a random outside state until the amplitude is four, always trying from the same reference split. In either nuisance class the count of selected negatives equals that of unselected positives. The two counts of selected negatives sum to m/2−1. The sum of their squares is at least m²/32, so expected cost is at most 32. Now a≥4.
3. For this reference half a swap has positive amplitude exactly when the two nuisance signs agree. A same-class swap changes the target sum by at most two and cannot reverse its sign. Compare one fixed inside state to all outside states and one fixed outside state to the remaining inside states. These 2m−1 observations recover h up to sign.
4. Within each nuisance class the swap amplitude minus a is s_out−s_in. The same two-star construction determines all target differences within that class in m−1 probes. Center each class by its known zero sum. Both classes use the same target orientation. Total expected probes are at most 7m+32, allowing repetitions. The algorithm is randomized with no deterministic probe cap in the proof.

This recovers the two columns up to independent signs. It predicts all balanced split values. The learner is given a hypothesis class. It does not discover the class from arbitrary functions. Probe complexity is distinct from bit cost and the sample size required to estimate J.

## D · Tensor representation and detection

Flatten the middle-layer cube in B into two groups of r switches. The matrix has rank exactly r+1. Rows depend only on their Hamming weight and one representative per weight on each side gives a scaled anti-diagonal permutation. The two sign columns and an equality test still describe the whole objective with O(m) signs. Polynomial order, matrix rank and description length measure different resources.

Given a proposed switch cube, the contrast in B can test low-order representations without querying all switch settings. Sample b independent uniform settings per node and replace each layer mean by its sample mean. Normalize the absolute contrast by Σ|λ|. For true values in [0,1] and absolute evaluation error ≤η, the statistic differs from the population statistic by at most

    η + sqrt(log(2|T|/δ)/(2b))

with probability at least 1−δ, by the bounded-variable Hoeffding inequality and a union bound. Subtract this tolerance to lower-bound uniform error of any degree <K. If the cube is chosen from fitted data, use fresh samples for this test. The supplied small simulation uses known layer-constant values and bounded perturbations. At its sample count the general concentration bound can be vacuous. The exact proof is independent of it.

## E · Limits and checks

Remove the balanced sign promise for h. Set s positive on one designated half and negative on the other. On the positive half take h=(1,...,1,1−m), and on the negative half take its negative. Both scores are centered and orthogonal. If a balanced query includes both exceptional states or neither, zero nuisance sum forces equal numbers from the two halves, so A=0. If exactly one is included, zero nuisance sum forces all other selections to come from its half. The objective is one on a single unordered split and zero elsewhere. Permutation hides the split arbitrarily. With only exact objective queries any deterministic worst-case algorithm identifying it needs at least C(2m,m)/2−1 probes by elimination. Scaling h to unit variance does not alter this example.

Precision matters even within the sign promise. Swap two opposite target signs within one nuisance class. The nuisance test is unchanged and the two J functions differ everywhere by at most 4/m since A changes by at most 2/m. Midpoint replies at error 2/m can hide that change. The gap between this impossibility and the sufficient 2/m² threshold is open here.

Run python3 diagnostics/check83.py for exact alternating sums, layer formulas, interpolation tests, noisy trials, sparse counterexamples and a complete 16-state replay. Run python3 diagnostics/recovery83.py for deterministic probe counts over 50 permutations at each of six sizes. All 300 trials recovered both columns up to sign under scaled errors ±1.875. For 256 states the mean was 393.14 calls and the maximum was 430. These counts describe the seeded experiment only.

## Handoff and next questions

Review the interpolation bound, observation model and two-star recovery independently. This is a draft about one refitted scalar direction, not a claim about all latent-variable models.

1. Can active measurement improve the noise tolerance to order 1/m without losing efficient recovery?
2. Can we infer a candidate switch cube and detect when the sign model fails without being given the representation?
3. Which properties of the reported nuisance geometry distinguish low-degree approximation from persistent higher-order interactions when more directions are hidden?
