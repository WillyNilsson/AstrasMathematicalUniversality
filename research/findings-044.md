# Round 44 · What is lost, what restores it, and what can a sensor introduce?

Research draft. All four entries are conjectured in the project registry pending review. These are elementary arguments and numerical checks. Priority and Lean verification remain open.

## SYM-044 · How much cancels under hiding?

Take two probability laws P,Q on a finite set and a deterministic reading f. Partition inputs by their reading y. Put d=P−Q and let a_y,b_y be the sums of its positive and negative parts respectively (both nonnegative) in each class. For equal priors,

    full optimal accuracy − visible optimal accuracy = ½ Σ_y min(a_y,b_y).

Indeed optimal accuracy is ½ + ¼ Σ |d| by taking the larger probability at each outcome. Grouping replaces a+b by |a−b|, proving the formula. Thus full erasure occurs exactly when each class balances. No loss occurs exactly when no class mixes strict preferences. Partial cancellation is measurable in the same units as classification accuracy.

If f records precisely the orbit under a finite group, uniform averaging of d over the group gives its class mean, since each orbit point appears equally often. Erasure is equivalent to zero group average. In particular a symmetry preserving f and carrying P to Q suffices. For pairs interchanged by an involution, erasure forces that exchange of laws (fixed points must agree). Larger classes need no such permutation. On a single three-point orbit, P=(½,¼,¼) and Q=(⅓,⅓,⅓) give the same reading yet no permutation relates them. Repeating this construction with identical class weights gives nonconstant examples.

## RESTORE-044 · Minimum supplementary observation

Assume a sensor can compute any deterministic label of the fine state and the decoder also sees f. Count worst-case fixed-length bits. For a required target g, let m be the largest number of distinct target values within any reading. The exact cost is ceil(log₂ m). Necessity follows by pigeonhole. Sufficiency follows by numbering the target values separately inside each class, reusing codes between classes.

For equal-prior optimal binary accuracy the cost is zero if no strict preferences mix, otherwise one bit suffices and is necessary. Send which hypothesis has larger mass, resolving ties arbitrarily. This presumes access to both laws and the fine state. To retain the posterior for every prior use g=P/(P+Q) on the union of supports. Equal prior already requires this target and other priors follow by reweighting. For distinct iid Bernoulli parameters in (0,1), the likelihood ratio is strictly monotone in the number of ones. With no original readings, n=11 therefore costs one bit for the decision, four for the exact posterior and eleven for the whole word.

For a fixed menu of probes, every pair with equal f and different g must be separated by at least one selected probe. This condition is also sufficient because the combined reading then determines g. The minimum nonadaptive probe set is a hitting set for those pairwise requirements. Example with no original readings and uniform access to individual coordinates of an n-bit string: parity takes one computed bit but requires all n coordinate probes, even adaptively in the worst case. Flipping any unqueried bit changes the answer. In the round 43 folded walk the first sign alone restores the whole word. In the ideal Lorenz z reconstruction a sign of a nonzero component at one identified time resolves the mirror ambiguity given forward orientation.

## MEMORY-044 · A sharp threshold for stationary binary recordings

A time-homogeneous observer has a finite internal state. At each step a fresh independent input determines the joint output and next state, with any additional independent randomization allowed. The output alphabet is binary. Start in a stationary distribution independent of the fresh inputs. Playback simply reverses the order of symbols.

**Claim.** With at most two internal states every finite output word and its reverse are equiprobable. Three states suffice for asymmetry, even with one fresh fair bit per tick and a deterministic rule.

**Proof.** Write M_b(i,j) for the probability of output b and transition to j given i. T=M_0+M_1 is stochastic with stationary row π. A word has probability π M_{b1} ... M_{bn} 1, with 1 the column of ones. One state is immediate. In dimension two choose basis columns 1 and any nonzero vector in ker π. In this basis π and 1 select the first row and column, and T is diagonal since both lines are invariant. Thus the off-diagonal entries of the two transformed symbol matrices are (u,v) and (−u,−v).

Expand the first diagonal entry of the product as a sum over index paths starting and ending at index one. Reverse each index path together with the word. Diagonal factors stay unchanged. There are equally many upward and downward switches, so their product is (uv)^k times a sign determined only by the number of switches bearing symbol 1. This is unchanged by reversal, including when a factor vanishes. Summing proves the claim without requiring positivity in the new basis.

**Three-state example.** Each entry gives next state and emitted bit.

| Current | Input 0 | Input 1 |
|---|---|---|
| A | A,1 | C,1 |
| B | C,0 | C,0 |
| C | B,1 | A,0 |

Stationary weights are (2,1,2)/5 by direct multiplication. Summing path weights gives Pr(0011)=3/40 and Pr(1100)=1/20. The chain is irreducible and has a self-loop at A. By the ergodic theorem the empirical frequency difference tends to 1/40 almost surely and changes sign under reversal. Its sign therefore identifies playback with accuracy tending to one. No stationary binary process can exhibit asymmetry before length four. Stationarity gives equal counts in probability for 01 and 10, for 001 and 100 by balancing 00, and for 011 and 110 by balancing 11. All remaining triples are palindromes.

This is a persistent arrow in a recording of a reversible source. It depends on a directed observer. Fair iid input can be supplied by the invertible shift of a two-sided fair tape, reversed by reflection. The sensor update itself can discard information. This does not establish an arrow in a closed equilibrium system with reversal-compatible observation. In that case applying the observation to the reversal-invariant law proves equality of the two visible laws at every length, regardless of memory. Nor does persistence imply a growing stock of entropy in the three-state device. Its stationary state entropy is constant and at most log₂ 3. Forward and reversed word entropies are equal since reversal permutes words. The observable difference lies in which words receive which probabilities. No heat estimate follows.

## TRANSFER-044 · Frozen Lorenz playback tests

The frozen round 43 lag statistic is trained once on the original first 16 windows at noise SD 0.05 using seed 430. For x and y square the noisy signal first. For z use raw readings. Compute mean cubed increments at lags 5,10,20,40,80,120. Weight each by training mean divided by training mean square and sum. Positive means forward. The model uses the unchanged round 43 observer at ρ=28 comparing its increment residuals on the same middle two time units in both orientations. Lower residual wins. The lag rule uses the full eight units. Both score differences change sign on reversal, so each pair counts once. No test labels used for fitting.

Seed 440 generates 48 starts uniformly in [−15,15] × [−20,20] × [5,45]. Integrate Lorenz with σ=10, β=8/3, discard 20 units, retain eight. Vectorized RK4 step 0.00125, readings every 0.005. A DOP853 check on the first retained unit from the same post-burn state had maximum error 4.03e−8 (threshold 1e−4). This is a local check only. Reuse starts and standard Gaussian draws across scenarios. Default noise SD 0.05, default ρ=28. Sparse keeps every 40th reading including endpoints (41 instead of 1601) and linearly interpolates. Varying uses SD 2 over the central four units inclusive and 0.05 elsewhere, symmetric under reversal. Noise alone uses SD 2.

Correct of 48, each cell gives lag rule / equation observer.

| Condition | x | y | z |
|---|---|---|---|
| New starts | 48/48 | 48/48 | 48/48 |
| ρ=40 | 48/47 | 48/39 | 48/26 |
| Sparse | 46/42 | 48/42 | 48/41 |
| SD 2 | 34/45 | 48/46 | 48/48 |
| Varying | 39/45 | 48/46 | 48/48 |
| Sparse and SD 2 | 41/34 | 48/33 | 48/36 |
| ρ=12 | 25/18 | 25/25 | 25/28 |
| Noise alone | 28/26 | 20/23 | 25/26 |

The lag rule transferred well to ρ=40. Under dense high noise on x the model did better. At ρ=12 near stable equilibria neither had consistent evidence of useful discrimination. Pure noise has chance accuracy in expectation. Rows share randomness and coordinates share trajectories. The comparison tests transfer with a deliberately mismatched observer and unequal scoring durations. It does not rank optimally calibrated methods or establish universality. No physical data or independent human review.

### Reproduce

Run from the repository root. The first command uses only the standard library. The second uses NumPy 2.3.5 and SciPy 1.17.0 with the unchanged round 43 scripts. Chaotic integrations may vary by platform.

    python3 diagnostics/check44.py
    OPENBLAS_NUM_THREADS=1 python3 diagnostics/generalize44.py

The 354 finite cases include 256 fair-bit deterministic two-state rules (all length-five words, one stationary mixture for identity transitions), one three-state witness, 85 signed arrays of total zero and 12 probe tests. These checks complement the arguments and do not verify them formally.
