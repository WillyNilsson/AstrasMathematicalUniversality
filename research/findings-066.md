# Round 66 · Sharp adaptive recovery, near-isometries and information loss

Research draft for independent review. The adaptive argument is self-contained. No priority claim, external literature check or Lean verification. All observation and cost models are specified separately.

## ADAPT-066 · Exactly 96 adaptive entry queries for the balanced 100-slot family

**Claim.** In V64's promised family with two unknown groups of 50 slots, deterministic exact worst-case adaptive query complexity is 96. This is query complexity with unrestricted computation. The constructed argument does not store or traverse the full tree.

**Observation model.** Label the groups by a binary vector x of length 100, weight 50, modulo complement. An entry with ones on S equals four if each group meets S evenly, and zero otherwise. Odd queries convey nothing. On even subsets the two values give the parity of the selected labels. Fix x_1=0. Coordinates 2 through 99 can serve as free binary coordinates, since the total parity fixes x_100. All linear functionals of the 98 free coordinates are available by including slot 1 as needed for even query size. After an independent query each answer leaves an affine hyperplane. Reparameterize by deleting a pivot coordinate. Each subsequent linear query on the new coordinates extends to an available query up to a known constant. Thus a candidate set in dimension d can be divided by any nonzero binary linear form, placing each child in dimension d−1.

**Lower bound.** There are M=binomial(100,50)/2=50,445,672,272,782,096,667,406,248,628 distinct partitions, since pair entries distinguish them. Then 2^95<M≤2^96 and each reply is binary.

**Early stages.** For S a set of m distinct points in the d-dimensional binary cube write W(q)=Σ_{x in S}(−1)^(q·x). This is the signed count imbalance. Orthogonality gives Σ_q W(q)²=2^d m, since cross terms for distinct points cancel in pairs. W(0)=m. Averaging over the remaining masks guarantees a nonzero query whose larger child has size at most

    b_d(m) = floor((m + floor(sqrt(m(2^d−m)/(2^d−1))))/2).

This is nondecreasing on the range used here, m≤2^(d−1). One can also pad any smaller candidate set to the current cap, pick a query on the padded set, and discard fictitious points. Starting with M, apply b_d at d=98 down to 8 inclusive. This takes 91 queries. The last eight caps, in dimensions 14 down to 7, are

    2721, 1384, 708, 366, 191, 101, 55, 30.

Every update is an integer square root of the floored radicand followed by integer division. The script also computes the capacity backward using the inequality m(2^d−m)<(2c+2−m)²(2^d−1) for m≤2c and child cap c. It gives capacity 51,125,231,553,473,136,265,391,025,342 at dimension 98, above M. At the final stages the second-moment estimate alone would lose a query.

**Terminal lemma.** Every set of at most 30 distinct points in dimension seven can be distinguished in five parity questions. Padding permits us to consider only the stated maximum at each stage. The successive capacities are

    dimension     7   6   5   4   3   2
    candidates   30  16   8   4   2   1

The trick is to count how many small imbalances are forbidden by divisibility. Put w(q)=#{x in S : q·x=1}, so W(q)=m−2w(q). The parity of w(q) is q dotted with the binary sum of the points. There is a hyperplane H of masks through zero on which w is even. When the binary sum is zero choose any hyperplane.

* **30 to 16.** If no query has |W|≤2, the 63 nonzero masks in H have |W|≥6 because W is 2 modulo 4 there. The other 64 have |W|≥4. Including the zero mask, the squared sum would be at least 30²+63·36+64·16=4192, exceeding 128·30=3840.
* **16 to 8.** Suppose no mask bisects S. On the 32 masks of H, W is divisible by four. At least eight of these masks have W divisible by eight, as proved below. Thus the energy is at least 16²+7·64+24·16+32·4=1216, exceeding 64·16=1024. This also handles size 15 by padding to 16.
* **8 to 4.** Without a bisection the energy is at least 8²+15·16+16·4=368, exceeding 32·8=256.
* **4 to 2 and 2 to 1.** The nonzero-mask bound gives b_4(4)=2 and b_3(2)=1.

**The eight-mask step in detail.** On H, w is even. The parity of binomial(w,2) is therefore the parity of w/2. Over binary arithmetic the function

    f(q)=1+Σ_{unordered pairs x,y in S} (q·x)(q·y)

equals one exactly when w is divisible by four, i.e. when 16−2w is divisible by eight. In linear coordinates on H this is a polynomial of degree at most two on five bits, with f(0)=1. Reducing repeated variables via z²=z leaves a nonzero multilinear polynomial. A monomial of maximum degree j≤2 retains coefficient one after fixing the other 5−j bits arbitrarily. On each resulting j-cube the polynomial is one an odd number of times, since summing modulo two picks out that full monomial. Hence at least 2^(5−j)≥8 masks work, including zero. The script separately enumerates all 32,768 multilinear polynomials of degree at most two with constant term one on five bits and checks this minimum.

**Conclusion.** The upper bound is 91+5=96, matching the binary lower bound. Equivalently, at each step pick a most balanced available nonzero parity, breaking ties deterministically. This improves the 98 fixed queries in V64 and the 97 adaptive upper bound in V65. The proof applies to this exact noiseless promise. It says nothing about efficient evaluation of the best split on the enormous initial set. The code constructs only small terminal trees and checks arithmetic, not the full decision tree.

## DEGEN-066 · What near-compatibility costs

For the shear H=[[1,1],[0,1]] measure expansion in both directions as in V65. Bound the Euclidean spectral condition number of the positive metric G by L≥1. Then

    minimum K(G) = sqrt(1+1/(4L)) + 1/(2 sqrt(L)).

Indeed for G=[[a,b],[b,c]], the two squared singular values multiply to one and sum to tr(G^(-1)HᵀGH)=2+a²/det G. Thus K−1/K=a/sqrt(det G)≥1/sqrt(L) by a≥λ_min. Equality holds for G=diag(1,L). A target k>1 requires and suffices to have a condition budget max(1,(k−1/k)^(-2)). For k=1+ε the minimum condition grows as 1/(4ε²). The coordinate system matters for the condition budget.

The exponent generalizes. For a single unipotent Jordan block of fixed size s≥2 with unit superdiagonal the required condition number grows as Θ_s(ε^(−2(s−1))). For the upper bound take G with diagonal entries 1,δ^(−2),…,δ^(−2(s−1)), δ=ε/(1+ε). In orthonormal coordinates the superdiagonal becomes δ. The forward norm is at most 1+δ and the inverse norm at most 1/(1−δ). For the lower bound H^p has top-right entry binomial(p,s−1). The Euclidean norm is at most sqrt(cond G)(1+ε)^p. Taking p=floor(1/ε) gives the result as ε tends to zero. This argument is specific to the stated blocks.

## CORE-066 · Finding a small irreducible conflict

Given a monotone test for feasibility of a subset of a finite infeasible family, keep a selected set and an ordered pool. Initially select nothing. While the selection is feasible, binary search for the first prefix of the pool that makes it infeasible. Add the last item of that prefix to the selection, drop that item and the entire later suffix from the pool, and repeat.

The selection plus pool stays infeasible. Deleting any selected item from that union leaves a feasible family immediately after it is selected by prefix minimality, and this remains true after later deletions. The final selection is thus inclusion-minimal. For N inputs and a bound D on inclusion-minimal conflict sizes this costs at most 2+D(1+ceil(log₂ N)) feasibility calls including the initial test. This counts calls, not constraints read per call. By V64–65, D=d(d+1)/2 works for loop metric feasibility or fixed stretch thresholds. The returned conflict need not have smallest cardinality. A fixed-threshold certificate need not achieve the family's optimal distortion.

The implementation handles exact compatibility in dimension two. Reduce the linear constraints to a basis of symmetric forms. Some form is positive after optional sign reversal iff the determinant quadratic ac−b² has a positive direction on this subspace. This is immediate in dimensions zero, one and three. In dimension two use the cross coefficient and the determinant test for a negative semidefinite quadratic. The 4,096-item tests are intentionally padded with identities and validate extraction, not large-scale performance on diverse inputs.

## INFO-066 · Which geometry survives an observation?

Take a smooth positive finite probability law p_i(θ) and deterministic reporting map Y=f(i). In direction v put s_i=∂_v log p_i. The score for report y is the conditional mean of s over its fiber by differentiating the sum of probabilities. Thus

    I_full(v,v) = I_report(v,v) + E Var(s | Y).

This is the classical Fisher information decomposition by conditional variance. Polarization gives the full metric tensor. Equality holds in a direction exactly when the score is constant on each fiber. A direction is invisible exactly when the score has conditional mean zero. These conditions are local in parameter and do not imply global identifiability.

For a concrete surface use four equally likely outcomes at the origin with probabilities (1+u+v,1+u−v,1−u+v,1−u−v)/4 on |u|+|v|<1. The full metric at zero is identity. Grouping the first two and last two outcomes gives diag(1,0). Grouping by odd versus even positions gives diag(0,1). A recorded fair random choice of grouping gives I/2 per observation, whereas collecting both reports on the same underlying sample identifies the outcome and restores I.

Operationally, for a known smooth coordinate chart the target metric in a direction is the limit of twice the KL divergence from θ to θ+tv divided by t², by Taylor expansion and probability normalization. Values on basis directions and pairwise sums determine all entries. A finite step is an approximation. This recovers local statistical geometry of the available experiment only. No estimator based solely on the first grouping can distinguish the displayed law from one with v deleted. This is an obstruction even to recovering the dimension of the hidden statistical image.

### Reproduce

Run python3 diagnostics/check65.py for V65 or python3 diagnostics/check66.py for this round. The 697 V66 cases comprise one arithmetic certificate, 300 seeded terminal trees, one exhaustive quadratic-support check, 32 conflict searches, 20 shear budgets and 343 score directions. The analytic proofs are separate from the diagnostics.
