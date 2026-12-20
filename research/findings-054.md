# Round 54 · Reading the direction of time with feedback

Draft for independent review. This round compares one stationary law with its own time reversal. Each reading is one bit from a passive sensor applied to the current letter. A fixed sensor repeats one memoryless channel with fresh randomness. A predetermined schedule may change that channel with time. An adaptive sensor may use past responses. The decoder sees the transcript. No access to unreported input or shared instrument noise is assumed.

## REV-054 · Stationary construction

Fix h≥1. A block has B=3h+3 letters. Start with a marker, then an endpoint U uniform on the four-cycle 0,1,2,3. Follow with h independent triples

    (A_i, X_i, A_i),

where A_i is a fair bit and X_i is one letter representing two independent fair signs. End with V=U+P modulo four, where P is the product of X_i[A_i]. Use disjoint alphabets for marker, endpoints, addresses and sign pairs, totalling 11 symbols. Concatenate independent blocks in both directions and randomize the phase uniformly. This gives a stationary finite-state law. A generator need only store a position, U, running parity and the current address, hence O(h) states. It is periodic in phase.

Time reversal gives the same block scheme with V=U−P. Indeed a reversed marker is followed by the reversed data of the preceding block. Reversal exchanges the endpoints and reverses the order of the triples, preserving their distribution and product. The old V is uniform independent of all triples because U was uniform. Thus even the marker pattern and address repetitions have the same law in both orientations.

**Every fixed binary sensor misses the direction at every length.** Conditional on any triple sequence, the endpoints are uniform directed neighbours. If the probability of reporting one at vertex u is p_u, the joint probability of two ones is Σ_u p_u p_{u±1}/4, independent of direction. Both individual marginals are also identical. This determines the entire binary pair law. Fresh randomness separates those readings from the interior given the triples. Equality carries through concatenation, truncation and the phase mixture. This proves reversibility of the observed process, without asserting independent readings.

**One adaptive bit per time is enough for exact recovery.** In T=2B−1 steps, test for a marker until the first hit. The remaining window includes a full data segment. On U ask whether U belongs to {2,3}. On each triple read A_i, then the negative-sign bit of its selected coordinate and ignore the repeat. On V ask whether V belongs to {0,3}. The XOR of the two endpoint bits equals zero for V=U+1 and one for V=U−1, checked on the four vertices. XOR with all selected negative bits gives the orientation. After synchronization the schedule uses position counting and one address bit. It requires O(h) controller states, or constant additional memory given a synchronized position clock. It does not need unreported letters.

## PRODUCT-054 · A feedback criterion and exact bias

Total variation (TV) between the two transcript laws gives optimal equal-prior success (1+TV)/2. First align a full data segment. Grant a predetermined decoder every address and both endpoints at no cost. Conditional on the observed interior the two directions mix the same two disjoint directed-edge laws with exchanged weights. Their TV therefore equals the absolute conditional mean of P. The binary endpoint tests above already capture this TV. Reading addresses with the prescribed bit is also possible.

In a more general aligned model take independent triples with an address A and payload X, a selected sign Z(A,X) fair conditional on A, and allowed binary payload tests g. Assume the address can be read in time and the decoder knows it. Set

    c(g,a) = E[ |E[Z | A=a,g(X)]| | A=a ],
    b = max_g E_A c(g,A),     a* = E_A max_g c(g,A).

For iid triples with a fixed menu, optimal predetermined TV equals b^h. With timely access to the current address, TV equals (a*)^h. In the latter statement endpoint tests must be available as above. The upper bound permits an observer to see both endpoints for decoding, with only U available before the payloads. Given a transcript, addresses and U, the posterior before observing V factors over payloads, since each realized branch fixes its tests. The absolute posterior mean of P is the product of the absolute local means. Integrate the last factor first. Independence of the next triple bounds its expected contribution by a* even given the earlier transcript. Repeat backwards. Local maximizers attain the bound. The fixed case uses one test per time independently of the address. For continuous menus replace maxima by suprema with appropriate measurability assumptions, or restrict to finite menus as here.

Thus this family has exponential gain exactly when 0<b<a*. If every fixed policy is blind, each adaptive path also has identical probability under both laws, by comparing with its predetermined branch. Feedback amplifies weak distinguishability. It cannot extract a signal from a class in which every sequence is exactly blind.

For our fair signs c(g,i)=|E[X_i g(X)]| with binary responses coded ±1. The sum of both absolute correlations is at most E|X_0+X_1|=1 by aligning signs. A coordinate test attains equality. Thus b=1/2 and a*=1. With exactly j timely address choices at predetermined locations and the other payload tests fixed, the aligned optimum is 2^(j−h). Independent payload response flips of probability η multiply it by |1−2η|^h if addresses and endpoint responses stay exact.

### Removing alignment

For predetermined schedules grant the decoder the phase. Any fragment missing either endpoint has identical distribution under the two hypotheses because a single endpoint is uniform independent of the interior. Each complete data segment contributes at most 2^(−h). In a length 2B−1 window there is one complete data segment except when starting immediately after a marker, when there are two. Independence of blocks and the product TV upper bound give

    TV_predetermined ≤ (1+1/B) 2^(−h),      TV_adaptive = 1.

External randomness in a predetermined schedule is handled by conditioning on the seed. The aligned fixed optimum is exact. The stationary fixed bound is an upper bound. This comparison concerns equal observation budgets, not the ratio of times needed to reach a given error. It differs from round 53 by making the hypotheses genuine time reversals and hiding all direction from each single repeated binary channel.

## TEST-054 · Independent calculation and classical comparison

The aligned one-triple calculation reduces to the classical CHSH XOR game. Write X_0=R and X_1=R(−1)^Y with R a fair sign independent of fair Y. Then E[X_A g(X) | A] equals E_Y[(−1)^(AY) f(Y)] for f(y)=E_R[R g(R,R(−1)^y)]. Taking absolute values for each A is equivalent to choosing a sign response for that address. The optimum is the classical bias of the 2 by 2 Hadamard matrix, 1/2 (success 3/4), directly bounded by (|f(0)+f(1)|+|f(0)−f(1)|)/4≤1/2. Every extremal f is achievable. We do not use an unrestricted parallel repetition theorem. The sensor has one local payload bit per triple. The product calculation depends on this restriction.

The separate direct calculation enumerates forward words and reverses them literally. It gives the decoder the addresses, enumerates every binary partition of each endpoint and payload modulo independent complementation, and compares transcript counts without using the product formula. Predicted fixed TV is 2^(−h), with no detectable difference when both endpoint tests are identical. An adaptive decoder is also checked for every start phase using a repeated word as an alignment test. The theoretical proof covers independent neighbouring blocks.

| h | Words per law | Schedules | Maximizers | Observed best fixed TV | Adaptive TV |
|---|---:|---:|---:|---:|---:|
| 1 | 32 | 512 | 12 | 1/2 | 1 |
| 2 | 256 | 4,096 | 72 | 1/4 | 1 |

The search checks optima in the aligned experiment. It does not optimize the unknown-phase schedule. This is a separate calculation on shared model assumptions, not independent human review.

## LIMIT-054 · A barrier for the round 53 rank recursion

The full exponential lower bound remains open. Here is a limitation of the particular interval recursion. It can return a capacity at least of order (ln n)^2 for an actual tensor with polynomial sum of cut ranks, even when its true minimum witness span is two. A witness is a tuple of arguments on which the multilinear form is nonzero. Its span is the dimension of their common linear span.

Recall the recursion. A singleton has capacity one. For each cut with child capacities S,T and rank r, the candidate is the largest integer u from max(S,T) to S+T with binomial(2u−S−T,u−S)≤r. The capacity is the minimum over cuts. The candidate is nondecreasing in each child capacity.

Set b=ln n for sufficiently large n, f(l)=ceil(b ln(1+l/b)), q the least even integer ≥f(n), and t the least integer with q^t≥n^4. Take ranks r_j=q^min(j,n−j,t). Their sum is ≤(n+1) q n^4. We claim every interval of length l has capacity ≥f(l).

The claim holds at l=1. For a split at i≤l/2 (interchange left and right if necessary), the sufficient binomial uses a=f(l)−f(i) and c=f(l)−f(l−i). Subadditivity of f gives a+c≤f(l) and c≤f(i)≤i. Hence binomial(a+c,c)≤q^i. With x=i/l we also have

    a ≤ b ln(1/x)+1,     c ≤ 2bx+1.

Since x ln(1/x)≤1/e, ln(1/x)≤ln n and 2x≤1, we have ac≤4b² for b≥1. When a,c>0 the binomial theorem gives ln binomial(a+c,c) ≤ a ln(1+c/a)+c ln(1+a/c) ≤ 2√(ac) using ln(1+z)≤√z. Zero cases are immediate. Thus the binomial is at most n^4 as well. The actual global rank at this split is at least min(q^i,q^t) because there are at least i slots to either side. Induction proves the claim.

These profiles are realizable. In an even q-dimensional contrast space pair slot j with n+1−j for 1≤j≤t, where 2t<n for large n. Use a nonsingular alternating bilinear form on the outer pair and the Euclidean dot product on the other pairs. Multiply these evaluations and apply the same nonzero linear functional to each unpaired slot, multiplying those values too. Crossing pairs contribute rank q each by tensor product, exactly as prescribed. Reversal negates the tensor. Span one cannot witness it because the outer alternating form vanishes. Span two suffices by choosing a vector outside the linear functional's kernel for all but the last slot and choosing the last to pair nontrivially. The form can be extended to q+1 letters by projecting onto contrasts.

This does not exhibit a tensor of high actual witness dimension or a source invisible to every randomized reduction. It shows that optimizing the round 53 interval recursion alone cannot universally replace its quadratic logarithmic capacity estimate by a linear logarithmic one. Other arguments using ranks, subspace alignment or channel blindness remain possible.

### Reproduce

Run python3 diagnostics/check54.py with the standard library. Five finite interval-profile checks plus 4,608 aligned schedules. The large-n argument is analytic. No literature priority claim or Lean verification. Review priorities are endpoint conditioning, the observation menu, and whether the recursion limitation can be bypassed using information beyond the cut dimensions.
