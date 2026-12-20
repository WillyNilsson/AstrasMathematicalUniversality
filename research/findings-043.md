# Round 43 · What can a recording tell us about time?

Research draft for independent review. All four entries remain conjectured in the registry. The arguments below use standard probability identities and direct calculation. No priority claim or Lean verification.

The practical question is which differences survive observation. Two recordings may agree on every visible detail while disagreeing about the underlying state. Whether this matters depends on what we want to infer.

## ARROW-043 · Direction and the cost of hiding information

Take finite path spaces, a forward law P and a reversal involution Θ, including the appropriate parity of each variable. Write Q = Θ_*P. For two equally probable orientations, choose the larger path probability, breaking ties fairly. Summing half the larger probability at each outcome gives optimal accuracy (1 + TV(P,Q))/2, where TV is half the sum of absolute differences.

Let K_x be the distribution of readings given path x, S the visible reversal, and L_x = S_*K_{Θx}. Then QL = S_*(PK). Take common support for the two joint laws below and use base-two logarithms. Write D for KL divergence and G for the mean conditional divergence of the hidden paths given the same observation, averaged under the forward observation law.

    D(P || Q) + E_P D(K_x || L_x) = D(PK || QL) + G
    G = E_{y ~ PK} D(P_K(X | y) || Q_L(X | y)).

Indeed, expand the expected log ratio of P(x)K_x(y) to Q(x)L_x(y) first by x and then by y. The sensor term measures how differently the recording procedure treats the two orientations.

When K=L, simple hiding cannot produce a detectable arrow from a reversible law. The entire divergence survives precisely when each observed y determines the forward/backward likelihood ratio on its possible inputs. This follows by setting the two conditional distributions equal and cancelling the common kernel. Equal classification accuracy alone only requires no mixing of strictly opposite likelihood preferences within a reading.

For K=L let Δ be the loss of optimal accuracy. Then

    0 ≤ Δ ≤ (1/2) sqrt((ln 2) G / 2).

To see this, joint TV equals full TV by cancellation. Insert the intermediate joint law with forward visible marginal and backward conditional. Triangle inequality bounds full TV by visible TV plus the forward mean of conditional TVs. Apply Pinsker's inequality and concavity of square root. Projection gives the lower bound.

There is also a bounded alternative to G. Under the equal mixture let T label orientation and X,Y denote path and reading. For a common channel, the chain rule gives I(T;X) − I(T;Y) = I(T;X | Y) ≤ 1 bit. This quantity counts uncertainty about one binary question. KL measures average log evidence, which can grow without bound.

Only where the appropriate forward and reverse path weights encode physical entropy production can one convert their mean log ratio in bits by multiplying by k_B ln 2. That requires specifying the physical model, upstream preparation, reversal protocol and bath assumptions. Playback accuracy alone supplies no heat estimate.

## HIDDEN-043 · Two ways a recording can look irreversible

*Preparation.* Rotate an n-bit ring one cell per tick, n ≥ 2. Reflection j ↦ −j conjugates rotation to its inverse and fixes the sensor at zero. Initially bit zero is Bernoulli(p), 0 < p < 1, and all others are independent fair bits. Rotation permutes configurations so joint entropy stays n−1+h₂(p), with h₂ binary entropy. The sensor's marginal entropy rises to one after one tick for p ≠ 1/2, then returns to h₂(p) at tick n. Over n consecutive readings starting at zero, playback reversal exchanges the biased and fair endpoints. Adding their two Bernoulli divergences gives

    D(record || reverse) = (p−1/2) log₂(p/(1−p)).

The preparation singles out an endpoint. Uniform preparation removes this arrow. A reversible equation alone does not ensure a symmetric recording law.

*Sensor memory.* Start with stationary independent fair bits. Record each current bit and a noisy copy of the preceding bit, flipped independently with probability 0 < r < 1/2. Marginalize the bit before the window, making the first copy fair. Reverse the order of pairs without changing entries within pairs. In the forward likelihood each internal copy disagrees with its reference with probability r. In the reversed likelihood it is tested against the next bit, independent and fair. The boundary factors cancel in the ratio. Thus

    D(record || reverse) = (n−1)(1/2−r) log₂((1−r)/r).

The input law is reversible. The sensor has a built-in past reference, so K differs from L. The current-bit stream is included verbatim, hence G=0 and the sensor term accounts for the whole divergence. This example depends on the specified playback convention.

## FOLD-043 · One hidden choice erases all direction evidence

Take n independent signed steps with probability p in (1/2,1) of positive. Reversing a walk reverses order and negates steps. Q is therefore iid with parameter 1−p. Keep only whether consecutive steps differ. This observation commutes with reversal. Every visible sequence lifts to exactly two paths x and −x by choosing the first sign. Since Q(x)=P(−x), the two laws give identical probabilities to each pair. Direction accuracy drops to 1/2 and

    G = n(2p−1) log₂(p/(1−p)).

With the full path, majority vote is optimal, with half credit for ties. Its accuracy equals the best probability of recovering the entire path from the changes when told it ran forward. Indeed, the latter sums max(P(x),P(−x)) once per pair. Full direction accuracy sums the same maxima twice with weight 1/2.

Under the equal mixture M of P and Q, each pair has equal conditional weights. Its visible law is unchanged, so H(M)=H_P(Y)+1. Also H(P)=H(Q). Consequently

    H_P(X | Y) = 1 − JS(P,Q),

where JS is Jensen–Shannon divergence, equal to I(T;X). Majority error tends to zero by the law of large numbers. Given Y, only the binary choice remains, so conditional entropy is at most binary entropy of optimal lift error by concavity. Thus residual uncertainty under the forward law tends to zero while lost KL diverges. The assumption of known orientation supplies precisely what makes the lift reliable.

For p=0.8, n=11, enumeration gives full accuracy 0.98834579456, folded accuracy 0.5, residual forward entropy 0.05064078 bits and lost KL 13.2 bits. Adding the first sign restores the full path. The key distinction is between ambiguity within one explanation and disagreement between explanations.

## LORENZ-043 · A different hidden sign

Use x'=10(y−x), y'=x(28−z)−y, z'=xy−βz with β=8/3. Assume bounded exact continuous histories with known forward time for the reconstruction argument.

* Given x, drive the y,z equations with that reading. Half the derivative of squared error is −δy²−βδz² because cross terms cancel. The error norm decays at least as fast as exp(−t).
* Given y, drive x,z. The x error decays at rate 10 and the z error satisfies δz'=yδx−βδz, hence also decays for bounded y.
* Given z, set U=x², V=y², W=xy. Differentiation gives U'=20(W−U), V'=2((28−z)W−V). Eliminate W=z'+βz from these two equations by setting A=U−20z and B=V−56z+z². The resulting observer needs no numerical derivative of the measurement.

      A'=20(βz−U)
      B'=2((28−z)βz−V)
      W'=10V+(28−z)U−11W

Recover U,V algebraically from A,B,z. Errors in A,B decay at rates 20 and 2, forcing a stable W equation with rate 11. Taking the initialization time to minus infinity gives uniqueness among bounded histories in all three cases. With z alone the matrix with rows (U,W),(W,V) gives (x,y) up to simultaneous sign. By uniqueness of the ODE one sign choice at a nonzero point fixes the entire trajectory. If both vanish the axis is invariant. The transformation (x,y,z) ↦ (−x,−y,z) preserves the equations and the whole z recording. Equal prior weight on distinct mirror partners forces chance performance for that sign. This symmetry preserves time direction, unlike the fold's exchange of forward and backward probabilities.

### Independent benchmark

One DOP853 orbit from (1,1,1), tolerances 2e−12 relative and 2e−14 absolute, 20 time units discarded, 32 adjacent eight-unit windows restarted at shared endpoints, step between readings 0.005. Add Gaussian noise in coordinate units with seed 430, reusing standardized draws across noise levels. Reverse the same noisy data for each paired comparison. Seed 431 balances presentation direction. Integrate each zero-initialized observer with RK4 and linearly interpolated input. Choose the orientation with smaller RMS discrepancy between observed increments and integrated model rates over forty 0.05-unit blocks in its final two units.

| Noise SD | x alone | y alone | z alone |
|---|---:|---:|---:|
| 0 | 32/32 | 32/32 | 32/32 |
| 0.05 | 32/32 | 32/32 | 32/32 |
| 0.5 | 32/32 | 32/32 | 31/32 |
| 2 | 25/32 | 32/32 | 30/32 |

For known forward playback at SD 0.05, hidden-coordinate RMSE per component over the last 401 samples was 0.01744, 0.01535 and 0.17569 respectively. The z score uses the top nonnegative eigenvalue (clipped at zero) and eigenvector, accepting the better sign at each time. This can hide sign switches. For actual signed recovery, averaging squared distance to opposite partners gives squared estimate norm plus squared truth norm. The optimal zero estimate thus has RMSE 8.41882 on the mirror-balanced targets, even with exact z.

As a control, compare the same middle two units [3,5] in both orientations. Separately use means of cubed increments at lags 5,10,20,40,80,120 samples on x², y² or z over whole windows. Normalize each feature by training RMS and take a dot product with the mean normalized forward vector learned on the first 16 windows. Reversal negates every feature. Evaluate both methods on the last 16 windows.

At SD 0.05 and 0.5 both methods got all 16 for each coordinate. At SD 2 the lag method got 16 for each, the matched observer got 15,16,16 respectively. The simple comparison uses labeled examples and a longer scoring interval. There is no demonstrated classification advantage for the observer. Its added output is a reconstruction with explicit ambiguity.

These are dependent windows from one numerical trajectory, with different relative noise across channels. The comparison is independent in method only. No population accuracy, thermodynamic conclusion or general proof of orientation identifiability follows. A useful next test would freeze the lag classifier and vary initial conditions, sampling rate and parameters on new trajectories.

### Reproduce

Run the following from the project root. Only the first check is part of routine diagnostics. Optional benchmark versions used were NumPy 2.3.5 and SciPy 1.17.0. Long chaotic trajectories can vary with platform.

    python3 diagnostics/check_arrow43.py
    OPENBLAS_NUM_THREADS=1 python3 diagnostics/lorenz43.py
    OPENBLAS_NUM_THREADS=1 python3 diagnostics/crosscheck43.py
