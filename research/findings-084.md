# V84 · Discoverability under relabeling, noise and changes of domain

DISCOVERY-084. One research round, A–E. Draft for independent review. No novelty or Lean claim. Measurements are evaluations of population objectives for chosen questions. A query is not a single statistical sample.

Use N=2m uniform states. Write y_C for the ±1 sign of a balanced split, positive on C. The inner product is the uniform mean of the pointwise product. A split and its complement are identical observations for our purpose. In V83 the centered unit target and nuisance scores s,h are signs, with each joint sign combination occurring m/2 times. Efficient information is

    J(C) = ⟨s,y_C⟩² if ⟨h,y_C⟩=0, and zero otherwise.

## A · What can be detected without labels?

For a transposition τ define p_τ = Pr[J(C)≠J(τC)] under uniform balanced splits. The multiset of rates is invariant under relabeling. Zero-rate swaps give an equivalence relation because symmetries compose and (ij)(jk)(ij)=(ik). Let p be the smallest positive rate when one exists. Test all swaps against b random splits. The chance of missing any positive-rate swap is at most C(N,2) exp(−bp) by a union bound. This uses up to b(1+C(N,2)) exact evaluations. It learns the classes of interchangeable states, not the values of an arbitrary objective.

For the V83 sign family with m divisible by four these classes are exactly the four sign types, and p ≥ 1/[16(m+1)]. Nuisance balance has probability at least 1/(m+1), since the central count is the most probable among m+1 possibilities. Given balance, independently choose half of each nuisance class. The probability of including i and excluding j is at least 1/4. Within one nuisance class swapping opposite target signs changes an even target sum by two and hence changes its square. Across classes, the swap destroys balance. Given the inclusion and exclusion, the probability of a nonzero original sum is at least 1/4. Indeed take two remaining opposite target signs in i's class. Among its m−1 remaining states, m/2−1 selected, the pair is separated with probability at least half. Conditional on separation, their two orders cannot both give sum zero. Equal sign types are interchangeable.

For V83's isolated signal on one unordered split among M=C(2m,m)/2, swaps across its two halves have rate 2/M and the others have rate zero (m≥4). Thus even two interchangeable classes can be harder to find than four. The rate measures visibility to this test. It is not a universal lower bound for all adaptive algorithms.

## B · Closing the noise-order gap in the sign model

**Claim.** For m≥64 divisible by four, both sign lists can be recovered up to independent signs in O(m) expected probes with arbitrary absolute evaluation errors ≤1/(16m). The error may depend on the probe history. V83's indistinguishable pair at error 2/m gives the matching order for uniform worst-case guarantees. The exact best constant is open.

In the proof rescale replies by m², so error is at most e=m/16. The true answer is the squared selected target sum on nuisance-balanced splits and zero elsewhere. The implementation uses a further factor 16 for integral thresholds.

1. Sample until the reading is at least m/2. Then C is nuisance-balanced and its absolute sum a is at least √(7m/16). A cross-class swap reads at most e. A same-class swap reads more than e since (a−2)²>2e for m≥64. Compare one inside state with all outside states and one outside state with all other inside states. This recovers h up to sign.

   A uniform trial succeeds with probability Ω(1/m). Given nuisance balance, the two positive-target counts are independent draws of m/2 from m with m/2 successes. Write r=m/4. Each count has mean r and variance m²/[16(m−1)]. Chebyshev on the interval within √m of r and unimodality give central mass Ω(1/√m). For integers √m/4 ≤ t ≤ √m/2 the mass at r+t relative to the center is

       ∏_{j=1}^t ((r−j+1)/(r+j))² ≥ exp(−2t²/(r−t+1)) ≥ exp(−8/3).

   Use log(1+x) ≤ x on reciprocal factors. There are Ω(√m) such offsets. Both counts in this interval give a≥√m and guarantee acceptance. Combine with A.

2. Match inside to outside uniformly within each nuisance class. Write d_i=(s_inside−s_outside)/2 for each of the m pairs. Selecting one endpoint per pair preserves nuisance balance and the target sum equals Σ d_i x_i, where x_i=+1 selects the inside endpoint. Constant pair means sum to zero. Split pairs uniformly into equal halves U,V. With constant probability each half contains at least m/8 nonzero d_i.

   Indeed if an inside class has k positives out of m/2, its outside positives number m/2−k. The expected number of opposite matches is [k²+(m/2−k)²]/(m/2) ≥ m/4. So the total reaches 3m/8 with probability at least 1/5 by boundedness. Conditional on that total, each half has expected count at least 3m/16. The variance in one half is at most m²/[16(m−1)]. A deviation of at most m/16 suffices for both halves, with failure probability at most 16/(m−1) by Chebyshev.

3. Try both orientations of U and V. For one of them the fixed inside choices on U give |D|=|Σ_U d_i|≥a/2. On V use the first |V| columns of a Walsh sign matrix H of power-of-two size P just large enough. For each row x evaluate the two choices x and −x on V, keeping U fixed. Subtract and divide by four. This measures D H d_V with coordinate errors at most m/32. Multiplication by Hᵀ/P estimates D d_V with total squared error at most (m/32)² by orthogonality. Each wrong sign on a nonzero coordinate costs at least D²≥7m/64. At most m/112 such errors occur. Selecting according to the estimated signs therefore produces absolute sum at least m/8−2m/112=3m/28 on the good event.

   Accept either orientation with reading at least m²/100, otherwise rematch. The preceding bound guarantees acceptance even after error because (3m/28)²−e≥m²/100. Each attempt costs O(m) probes, and fresh randomness gives constant conditional success probability. This is a probe bound. The direct implementation uses quadratic arithmetic in the Walsh step.

4. Orient s so the new reference sum A is positive. Acceptance gives A≥√(m²/100−e)>0.09m. A same-class swap either leaves the sum unchanged or changes it by ±2. A nonzero squared change has magnitude at least 4A−4>4e. Comparing the reading difference against ±2e therefore determines the target sign difference exactly. Use the same two-star comparisons within each nuisance class, then shift the recovered relative values to have class mean zero.

## C · A certificate that does not assume sign scores

Allow arbitrary centered real scores and an unknown nuisance subspace U. Normalize the full efficient target score r to unit norm, assumed known in scale. At a binary split the centered report space is one-dimensional. If any nuisance direction projects nontrivially it absorbs the target. Otherwise the reported information is ⟨r,y_C⟩². Thus the span V of informative report signs lies in U-perp and the centered subspace. At a full-value split, equality in Cauchy–Schwarz identifies r up to sign as that report sign.

Here is a stopping certificate using partial exact data. Obtain a full-value split, a zero-valued split with nonzero raw contrast against it, and informative signs spanning dimension N−2. The zero proves U is nontrivial. The centered space has dimension N−1, so U must be the one-dimensional complement of the observed span within that space. Every unmeasured split can now be evaluated by the orthogonality test. This infers the observable nuisance direction without being told its entries, its dimension or the four-class promise. The argument presupposes the binary efficient-information model and normalization. A complete table need not identify U in general. For the isolated signal, V83's single direction and the entire centered complement of the peak sign give identical tables.

The diagnostic samples 128 halves, then searches improving swaps for a peak, using only the reported values. With N=16 and seed 84 on a permuted V83 instance, it certifies rank 14, uses 175 distinct unordered splits including the search and predicts all 6260 remaining values exactly. This is an instance result. The stopping conditions may fail elsewhere and exact rank tests do not handle measurement noise automatically.

## D · Transfer to temporal direction

On the cyclic group of size 2N+1 choose a jump magnitude i from 1 through N and direction σ=±1 with probability (1+σ(θ s_i+η h_i))/(2N) for each signed jump, near zero. No self-loops are needed. Start uniformly, a stationary law by translation. Reversing time negates both parameters. At zero the two scores are σs_i and σh_i. A sensor reports direction and whether the magnitude belongs to C. Its two reported scores are σ times the sign of the class times the corresponding selected average. They are collinear, and refitting η gives exactly J(C). Independent increments also give independent reports over steps.

Consequently V83's order obstruction and B's measurement bound apply to designing sensors for this one local direction of time asymmetry. This is a constructed walk with a signed direction channel. It makes no claim about arbitrary dynamics, global time reversal tests or the number of sample transitions required to estimate the sensor objective.

## E · Checks, limitations and handoff

Run python3 diagnostics/check84.py and python3 diagnostics/recovery84.py. The checks cover 6435 predictions including the training splits, 120 swap rates, all 35 balanced sensor choices on a 17-site walk by summing explicit transitions, and 120 bounded-error runs. Probe runs use 30 seeds per size and three deterministic or seeded error policies reaching the bound. Mean evaluations for 128,160,256,512 states were 349.27,482.83,694.4,1329.37 respectively (rounded). The finite cap of 300m is a diagnostic failure guard only. No random trial establishes the adversarial theorem. An initial walk test reused the previous model's score arrays and failed. The corrected test uses local arrays for the eight jump magnitudes.

Priority for review is the polarization error budget and the dimension certificate. The swap rates, identifiable representation and probe cost are separate observables. The cheap algorithms require different hypotheses.

Questions for V85.

1. Can the exact stopping certificate be made stable when both the nuisance dimension and measured scores are uncertain?
2. Can we relate swap visibility to optimal adaptive effort, or construct systems with identical visibility and very different discovery costs?
3. Does the direction-of-time construction survive when a sensor sees only position classes, without a supplied direction channel?
