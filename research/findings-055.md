# Round 55 · Shared directions, distributed parity and quantum side information

Research draft for independent review. The quantum comparison is an aligned, distributed version of the round 54 experiment. It does not claim an unknown-phase quantum optimum, a quantum device experiment, or a violation of the classical result under its own assumptions. No formal verification or priority claim.

## ALIGN-055 · Even every cut spectrum can miss shared directions

For a nonzero real multilinear form F on n copies of the same Euclidean space, let m(F) be the smallest dimension of a subspace U with a nonzero restriction to U in all slots. This is the least span dimension of a nonzero evaluation. For fully centered word tensors use the zero-sum letter space. Then m+1 is the smallest fixed stochastic output alphabet that detects the tensor. Indeed a q-output channel has contrast rank at most q−1. Conversely a basis of m test directions can be encoded by small perturbations of m uniform rows, balanced in the last row, giving a strictly positive stochastic channel. This statement concerns one specified tensor, not necessarily every length of a process.

Take n congruent to 2 or 3 modulo four, n≥3. The determinant F on n vectors in R^n has m=n. In each mirror pair of slots j and n+1−j use the same coordinate permutation S_j sending the first two coordinate vectors to e_{2j−1} and e_{2j}, indexing from one. For an odd central slot send the first vector to e_n. Define G(x_1,…,x_n)=F(S_1 x_1,…,S_n x_n), with permutations mirrored. Both forms change sign under reversal. Every flattening over any bipartition has identical singular values for F and G because its two sides are multiplied by orthogonal tensor products.

Yet m(G)=2. Feed the first coordinate vector to the left half and any central slot and the second to the right half. The transformed arguments are a basis. A one-dimensional restriction vanishes by reversal antisymmetry. These are also examples on the centered space of n+1 letters by an orthonormal identification. Round 50's cyclic construction realizes sufficiently small multiples of either centered tensor as the first deviation from uniform iid. It uses residual suffix spaces as layers, letter restriction as the cyclic step and a uniform baseline loop. The letter steps sum to zero by centering. Small scaling preserves positivity after the initial coordinate is changed to normalized ones. Complete cycles give the specified tensor, so disappearance at the first length implies disappearance at all lengths for that particular construction.

Thus the spectra do not determine m. It does not refute an exponential rank lower bound for large m. Both examples have exponentially large total cut rank.

## MOMENT-055 · An exact test that keeps alignment

Define a polynomial for real F using the Euclidean tensor inner product and slot permutation operators U_σ.

    P_F(r) = Σ_{σ in S_n} r^(number of cycles of σ) ⟨F,U_σ F⟩.

**Claim.** For positive integers r, P_F(r)≥0, and m(F) is the smallest r for which it is positive.

Take a random complex matrix Z with r rows, with independent circular complex Gaussian entries normalized by E|Z_ij|²=1. Expanding E‖Z^{⊗n}F‖² pairs the n unconjugated entries with conjugated entries in all orders. For a pairing σ, column matches yield the tensor inner product and row matches force equality along each cycle, giving r choices per cycle. The pairing identity follows from independence and E[z^a conjugate(z)^b]=1[a=b] a! for a standard circular entry (polar integration). Thus the polynomial is the expected squared norm. It vanishes exactly when every entry of Z^{⊗n}F vanishes identically as a polynomial, by continuity and full support. Real and complex polynomial identities agree. The real entries test every tuple chosen from r common rows. Multilinearity extends this to their span. This proves the claim. Complex numbers are a proof tool here, not a sensor resource.

For the determinant, P_F(r)=‖F‖² r(r−1)…(r−n+1), by inserting the new element into permutation cycles or leaving it fixed. For the mirrored form P_G(2)>0. Orthogonal changes common to every slot preserve the polynomial. Independent slot changes generally do not. Computing all n! contractions is expensive. This criterion does not close the round 53 exponential gap. Its relation to standard Schur–Weyl theory and Gaussian moment identities should be included in any priority review.

## BIAS-055 · Correlated addresses and a resource-matched communication problem

An address string a in {0,1}^h has any known distribution p. Independently each of h isolated encoders sees a uniform pair of signs X_i=(X_i0,X_i1). Encoder i sees only X_i. It sends one classical bit to the decoder. No communication between encoders or back from the decoder is allowed. The decoder knows a and must predict Y=Π_i X_i,a_i. Its bias is E[Y times prediction], so accuracy is (1+bias)/2. Classical parties may share randomness. Quantum parties may additionally share an arbitrary finite-dimensional state before inputs arrive. They send the same number of classical bits. The decoder may measure its retained system jointly after receiving all messages. No quantum system is transmitted.

This is the aligned round 54 playback task under distributed access. The endpoint direction is θY where θ is an independent fair orientation. The two endpoint bits from round 54 recover this sign exactly. With θ fair, this sign gives no information about Y, and multiplying a guess by it exchanges guessing Y and guessing θ. For literal playback reversal p must be invariant under reversing the address order. Uniform and constant-string examples meet this condition. For general p the results concern parity prediction. No claim is made for a single joint encoder with all payloads.

**Claim.** Optimal biases are

    classical = max_a p(a),
    entangled = max Σ_a p(a) Π_i v_i[a_i],

where each v_i is a nonnegative Euclidean unit vector with two entries. The second expression is the injective Euclidean tensor norm for nonnegative p. With complete timely access to each local address the classical bias is one.

For a fixed address and deterministic classical encoders the posterior mean product factors. The mean absolute posterior for one sign given a binary response g is |E[X_ij g]| with responses coded ±1. The sum for j=0,1 is at most E|X_i0+X_i1|=1 after aligning signs. Hence the address average is bounded by the largest p times the product of those sums. Reporting the coordinates of a most probable string attains it. Shared randomness cannot increase this optimum.

### Quantum upper bound

Write the two effects of encoder i at x as (I+b A_i(x))/2 for b=±1 and Hermitian contraction A_i(x). The decoder's observable D_{a,b} for all received signs b is also a Hermitian contraction. The global expectation uses the tensor product of local effects and decoder observable in the shared state ρ. This remains true for general local instruments because no residual encoder systems are transmitted.

Set C_ij=E_x x_j A_i(x). On multiplying by Y and averaging over independent payloads the identity terms vanish. Summing over b reduces the contribution for a to

    Tr ρ [(⊗_i C_i,a_i) ⊗ D_a],
    D_a = 2^(−h) Σ_b (Π_i b_i) D_{a,b}.

This averaged decoder is a contraction. Define L=(A(+,+)−A(−,−))/2 and R=(A(+,−)−A(−,+))/2 separately at each encoder. Then C_0=(L+R)/2 and C_1=(L−R)/2. Both L,R are Hermitian contractions. Dilate each H on the same doubled space by the reflection with blocks

    [ H            sqrt(I−H²) ]
    [ sqrt(I−H²)       −H     ].

Use the same first-component embedding for both choices, embedding ρ locally. Each correlation remains unchanged because each term contains only one local C per site. For the dilated L,R, C_0²+C_1²=I. Hence |C_0| and |C_1| commute and their simultaneous eigenvalue pairs are nonnegative unit vectors.

For each a the operator in the trace is bounded above by (⊗_i |C_i,a_i|) ⊗ I via the spectral theorem. In the common local eigenbases the weighted sum of these upper bounds is diagonal with entries of exactly the displayed product form. Its expectation is at most the largest such value. This covers entanglement between different encoders and arbitrary decoder measurements.

### Attainment

Share one independent Bell pair (|00⟩+|11⟩)/√2 per encoder with the decoder. Encoder i measures v_i[0] x_0 Z + v_i[1] x_1 X, where Z and X are the real Pauli matrices. This squares to identity by anticommutation. Send the sign. The decoder measures Z or X on its half according to a_i, multiplies that outcome by the received sign, then multiplies the h resulting guesses. The Bell correlations are one on equal axes and zero on crossed axes, giving local bias v_i[a_i]. Independence attains the claimed bound. Thus separate pairs suffice even against the more general upper-bound model.

## ACCESS-055 · When correlations remove the gain

For independent address bits with probabilities p_i, the two biases are Π_i max_j p_i(j) and Π_i ‖p_i‖₂. For uniform addresses these are 2^(−h) and 2^(−h/2). At h=1 this is the familiar entanglement-assisted random access code related to CHSH. The exponential comparison is for biases, while both accuracies tend to 1/2.

The uniform example maximizes the multiplicative advantage for each h. A product of unit vectors has Euclidean norm one, so the quantum bias is at most ‖p‖₂≤√(max p). The ratio to classical bias is at most 1/√(max p)≤2^(h/2), attained at uniform p. In particular exact classical blindness cannot be turned into positive bias in this finite family.

For a uniform bit repeated h≥2 times both biases equal 1/2. Indeed the two products in the quantum objective sum to at most one by dropping all factors after the first two and using Cauchy–Schwarz. This extends to any distribution on the two constant strings by bounding both weights by the larger. More generally, if independent fair bits are copied across disjoint groups, each singleton group contributes 1/√2 to quantum bias and each larger group contributes 1/2. Classical bias is 1/2 per group. Only the singletons contribute to the ratio in this family.

For a public signal S about the address received by all parties before encoding and independent of the payloads, replace p by the posterior given S and average the corresponding optima. The upper bound follows by conditioning. The same Bell pairs suffice for all posteriors, since only the local axes need to change. Revealing j particular bits of an independent uniform address replaces h by h−j in both bias formulas. A classical representation change applied only to already reported data cannot increase optimal distinguishing ability. A lossless recoding preserves it. New gains require a change in available statistics, resources or computational restrictions. Here the local slot rotations change the measurement interface, and the Bell strategy changes the available shared state.

### Reproduction and limits

Run python3 diagnostics/check55.py with the standard library. Exact checks cover two three-dimensional tensors and six determinant moment families, all 165 distributions on two address bits with masses in eighths against all binary encoder pairs modulo complementation, and 64 rational Bell correlation cases. These checks do not certify the universal quantum upper bound or establish novelty. Priority comparisons include entanglement-assisted random access codes, distributed XOR games, Gaussian tensor sketches and Schur–Weyl theory. This draft uses no hardware results.
