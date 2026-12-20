# Round 53 · Counting cut ranks and using feedback on a fixed alphabet

Research draft for independent review. The first two results concern the dimension needed to hide a reversal gap. The other two concern passive discrimination between two different stationary sources. They do not identify those sources as reverses of one another. All logarithms below are base two. No Lean verification or novelty claim.

## TREE-053 · A bound using every consecutive rank

Let F be a nonzero multilinear form on n ordered vector arguments in a common finite-dimensional real space. Its witness dimension m is the least dimension spanned by arguments at a nonzero evaluation. Write r_j for the flattening rank at the cut after j arguments. Include both endpoint ranks of one.

**Local assertion.** At any split, restrict all arguments to an m-dimensional witnessing space. Choose a nonzero evaluation minimizing the sum s+t of the dimensions spanned by the left and right tuples. Contract the right tuple. The remaining form on the left has witness dimension exactly s on this space by minimality. Similarly the right contraction has dimension t. Necessarily s+t≥m, and

    r ≥ binomial(2m−s−t, m−s)

for that cut rank r. In detail the two spans together fill the witnessing space. Take a basis adapted to the intersection of dimension s+t−m, followed by separate complements of dimensions m−t and m−s. Keep the two tuples' basis coefficients fixed. For each subset I of size m−t of the complement indices make a left tuple using I and the common indices. Make the corresponding right tuple using the complementary set and common indices. Cross evaluations for distinct subsets omit a direction and vanish. Every diagonal evaluation is a nonzero polynomial in a variable common basis, since a permutation can restore the original witness for that subset. Multiply these polynomials and the determinant. Their product is nonzero over the reals, giving one basis with every diagonal entry nonzero. This diagonal matrix factors through the cut. This restates the split argument of round 52 so the dependence on the particular cut is explicit.

**Interval calculation.** Give each single slot capacity one. For an interval try every internal cut. If its two child capacities are S,T, assign that cut the largest integer u from max(S,T) through S+T for which

    binomial(2u−S−T, u−S) ≤ r_j.

Take the smallest result over cuts. This bounds the witness dimension of every nonzero form obtained on that interval by fixing outside arguments and restricting the vector space. Such operations cannot increase an internal cut rank. Induction uses the local assertion with s≤S and t≤T. If m exceeds both capacities, replacing s,t by S,T only decreases the binomial coefficient, which is increasing in either complement dimension. Otherwise the conclusion is immediate.

This is exact on pure products and determinants. For the latter, n arguments are necessary, and the cut ranks are binomial(n,j) by the permutation expansion. No upper estimate from the recursion can exceed the number of slots. The bound is not claimed to be optimal on all profiles.

## BUDGET-053 · Improved unrestricted-delay lower bound

Let D bound the sum of all cut ranks. Define h(x) to be the largest positive integer t with binomial(2t,t)≤x, or zero if none. For every fixed 0<δ<1 put α=(1+δ)/2. Then

    m ≤ 1 + Σ_{j≥0} h(D α^j / δ).

Only finitely many terms contribute. For an interval with N internal cuts, at least δN cuts leave at most αN internal cuts on each side. Indeed their count is 2 floor(αN)−N+2 when floor(αN)≤N−1. Pick one with original rank at most D/(δN) by averaging. Retain the child with larger actual witness dimension in the local assertion. If the dimension drops by t, both complement dimensions are at least t, so the drop is at most h(D/(δN)). At j steps back from the last split, the number of internal cuts is at least α^(−j) since the last split has at least one. Sum until reaching one slot. This proof uses a single nested path of contractions, not an independence assumption about cuts.

Since binomial(2t,t)≥4^t/(2t+1) and also ≥2^t, h(x)≤(log x)/2+O(log log(4x)) for x≥2. Write a=log(1/α)>0. Summing the decreasing arithmetic progression yields

    m ≤ (log D)^2 / (4a) + O_δ(log D log log(4D)).

For k visible letters, let F be a first nonzero reversal difference invisible under every fixed memoryless stochastic channel to k−1 labels. Every tuple of test functions spanning at most k−2 dimensions lies in a hyperplane containing constants. Such a hyperplane is a channel row space. Add sufficiently small multiples of k−2 complementary basis functions to uniform rows and subtract the sum of perturbations from the last row. Multilinearity and channel blindness then force m≥k−1.

For a d-state stationary edge-emitting model take D=2d. The forward series and its transpose with endpoints interchanged give the signed series by direct sum. The matrix of signed values on concatenations with prefix lengths 0 to n and suffix lengths n down to 0 has rank ≤D. Its upper blocks vanish by first discrepancy, and its diagonal blocks have ranks r_j. A square nonsingular minor in each diagonal block yields a joint triangular minor, bounding their sum. For a first difference from a specified iid law instead use D=d+1.

For each fixed δ the liminf of log D / √k is at least 2√a along any such family. Taking δ arbitrarily small after that limit gives

    log D ≥ (2−o(1)) √k.

This improves the previous leading constant one, without reaching a linear exponent. The following finite bounds use the exact sum, testing δ=1/b for b=2 through 16 with rational arithmetic and binary search. The comparison column uses the unrestricted real-valued formula from round 52, rounded up. Both columns concern D, not d.

| k | Earlier D lower bound | New D lower bound |
|---:|---:|---:|
| 64 | 168 | 1,238 |
| 256 | 44,615 | 31,478,090 |
| 1,024 | 2,979,957,394 | 36,571,539,479,549,881 |

## CLOCK-053 · Stationary feedback separation using seven input symbols

Let h≥1. Each block contains a marker followed by h pairs. Pair i consists of a fair address bit A_i and one symbol encoding two signs X_i=(X_i0,X_i1). Use seven distinct input letters in total. Addresses are iid and payloads are independent uniform sign pairs before conditioning. Under hypothesis θ∈{−1,+1} condition each block on

    Π_i X_i,A_i = θ.

Blocks are independent. Randomize the phase uniformly over B=2h+1 positions in a two-sided concatenation to obtain a stationary source. It is finite-state: one marker state, at most 2h address states storing position and running product, and 4h payload states storing those plus the address. Emit unrestricted payloads until the last and force the last selected sign to give θ. The phase is periodic. Mixing is not assumed.

Each time one noiseless bit may be read using any binary function of the current letter. The sensor has no direct access to past raw letters. For T=2B−1=4h+1 readings an adaptive policy achieves TV one. Test for a marker until the first hit. There is enough time for all h following pairs. Read each address, then select that coordinate of the next payload. The decoder multiplies the signs. The controller needs just a waiting mode, an address mode and two coordinate modes, with the transcript available to the decoder. After the first complete block further readings can be ignored.

**Upper bound for all predetermined schedules.** Grant the decoder the phase and all addresses. For one block and fixed sign-valued functions g_i of the payloads, the TV conditioned on addresses equals

    Π_i |E[g_i(X_i) X_i,A_i]|,

where the expectation is under independent unconditioned uniform signs. Indeed the conditional density under θ relative to the unconditioned law is 1+θΠ_i X_i,A_i. Push this through the tests and use independence. For a single fair sign X and binary response g, the mean absolute conditional expectation of X given g equals |E[gX]|, by the zero mean of X. The two absolute correlations at any payload sum to at most E|X_i0+X_i1|=1 by aligning signs. Averaging over addresses gives TV at most 2^(−h). Fixed coordinate tests attain this on an aligned block. Independent external randomness in a preset schedule cannot improve the bound by conditioning on the seed.

A block missing any payload gives no signal even with all addresses known, since its unobserved fair selected sign cancels the product. For window starts numbered 0 through B−1 from the marker, exactly one block has all payloads except at offsets 1 and 2, when two do. Summing block TVs by coupling and averaging over phase gives

    TV_fixed ≤ (1+2/B) 2^(−h),      TV_adaptive = 1.

This is an exponential separation in the ratio of distinguishability at the same horizon. It does not assert an exponential ratio of optimal sample sizes in unrestricted sensing models.

## TRADE-053 · Exact exchange rate in an aligned block

Give the decoder every address and allow the sensor the current address before b of the h payloads, at prespecified positions. At the other positions the current address is hidden from the sensor until after its response. Earlier addresses and responses may be used. Flip each payload response independently with probability η, leaving addresses exact. Then

    TV_opt = 2^(b−h) |1−2η|^h.

For a nonadaptive choice of which coordinate to read this follows by the same correlation product, choosing the indicated coordinate when available and a fixed one otherwise. For the upper bound with causal dependence, under the unconditioned law, for a given transcript and addresses the likelihood of each local response depends only on its own payload and the known past. The payload posterior therefore factors. The mean absolute posterior product is the TV. Integrate the last factor first. Given the past, averaging a fair unavailable address costs at least a factor two in this upper bound. An available address permits correlation at most one. A binary flip multiplies each absolute correlation by |1−2η|. Repeat backwards. This assumes the controller receives only the noisy responses, with no private raw observations, and no information about future addresses. Optimizing the positions with prior knowledge of the address string is outside this claim.

Thus a single timely address doubles TV until saturation in this model. With fixed 0<η<1/2 even full feedback suffers exponential attenuation. There is no proposed universal conversion between bits, memory and time.

### Reproduce

Run python3 diagnostics/check53.py with the standard library. The routine checks count 46 profiles, 27 noisy or noiseless address-budget cases and 584 aligned deterministic rule schedules modulo response complementation, with phase counts and marker alignment checks for h=1,2,3. The four finite D thresholds are computed in verbose mode. The script tests a repeated block for phase alignment, while the proof covers independent neighboring blocks. These checks do not prove the asymptotic estimate. Review priorities are rank contraction, the order of asymptotic limits and the causal information available in the feedback model.
