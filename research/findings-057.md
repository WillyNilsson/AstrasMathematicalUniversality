# Round 57 · Which labels are necessary?

Research draft for independent review, following rounds 53 and 56. No priority claim or Lean verification. All copy constructions below are algebraic. The search was designed with knowledge of V56. It tests identifiability within a specified family.

## SEARCH-057 · A supervised rediscovery experiment

Give a program h slots, s copies, and the freedom to partition their hs positions into arbitrary unlabelled blocks. Each block gets a separate orthogonal coordinate space. Sharing a block identifies the coordinate spaces. Assume equal slot dimension at least two. This includes arbitrary permutations before grouping. We supply the copying and grouping operations, the Gaussian permutation statistic at 1 and two calibration rules. The search gets no preferred assignment or slot-purity constraint.

For each partition evaluate the V55 permutation statistic on the embedded tensor power and divide by its value on the all-zero coordinate unit tensor, the product of the factorials of block sizes. Call this score S. Concretely, collect monomials by their multisets of (block, coordinate) pairs. Sum squared coefficient magnitudes times the product of factorials of pair multiplicities, then divide by the calibration. This counts matching permutations directly.

1. For a coordinate unit tensor with a single slot switched from zero to one, require score 1. This tests basis invariance on rank-one examples.
2. On each pair of slots put the two-dimensional identity matrix with all remaining slots fixed to coordinate zero. Require score s+1. This follows independently from the dimension of degree-s symmetric tensors on two coordinates, or the complete homogeneous polynomial at (1,1).

Among passing partitions minimize block count. Restricted growth strings enumerate partitions exactly once. Two signed inputs per setting are held out of selection. The reference averages independent column permutations with the first column fixed by simultaneous row symmetry.

| Slots | Copies | Candidates | After units | After pairs | Cheapest in copy order |
|---:|---:|---:|---:|---:|---|
|2|2|15|4|3|01 01|
|2|3|203|25|9|01 01 01|
|2|4|4140|225|29|01 01 01 01|
|3|2|203|8|4|012 012|
|3|3|21147|125|13|012 012 012|
|4|2|4140|16|5|0123 0123|

The 29,848 candidates include 63 survivors across settings. All 126 signed comparisons agreed exactly. Exhaustive search grows as the Bell number of hs. The proof below allows direct synthesis. These experiments do not establish unsupervised invention of the operations or discovery from a quantum success probability alone.

## LABEL-057 · Complete classification inside this family

**Claim.** For any h≥2, s≥1, the probes pass exactly when each block contains only one slot type and at most one slot type is split across multiple blocks. Every survivor gives the same score on every tensor as V56's slot labelling, namely D_s M_s, the squared norm after slotwise symmetric projection. In particular the minimum is uniquely the h slot blocks up to renaming. There are 1+h(Bell(s)−1) survivors.

**Purity.** Switching slot i on a coordinate tensor changes the calibrated score to the product over blocks of 1/binomial(b,t), where b is the block size and t its number of occurrences of i. Equality to one forces t=0 or b in every block. Testing all slots gives purity.

**Projection.** With purity, the normalized score is the inner product of F to tensor power s with its average under independent permutations inside each block. This average is an orthogonal projection. It contains the fully slot-symmetrized subspace in its range. Splitting just one slot leaves the projected vector unchanged. Indeed after symmetrizing all other slots, simultaneous copy permutations still fix the vector, and the other slots separately admit every permutation. Composing with their inverses gives invariance in the remaining slot. This also shows that one whole symmetrization can be skipped.

**Necessity.** Put the identity on two slots. Identify binary strings of length s with the subset of positions carrying one. The two-slot tensor power is the sum of e_U tensor e_U over all subsets U. Other slots are fixed. On k-subsets let P and R be the two averaging projections for the partitions of the s positions. The score from this layer is tr(PR), by expanding the two equal indices. Both projections contain the constant line, so the trace is 1 plus the squared Frobenius norm of the product of their centered projections. Passing requires equality in all s+1 layers. Equivalently every pair of invariant statistics from the two sides has zero covariance on a uniform k-subset.

Suppose both partitions split. Choose proper nonempty blocks A,B on opposite sides, sizes a,b and intersection size c. The singleton layer requires c=ab/s by the two membership indicators. This already rules out singleton blocks. Otherwise consider k=2 and indicators that both points lie in A or both in B. Independence requires

    c(c−1)/[s(s−1)] = a(a−1)b(b−1)/[s²(s−1)²].

Substitution of c=ab/s reduces to (s−a)(s−b)=0, impossible. Thus at most one slot splits. Conversely the projection argument proves sufficiency. For example, partitions 12|34 and 13|24 with four copies fool singleton covariance alone. The pair layer detects them.

**Scope.** This characterizes exact normalized moments in the partition family. Other transformations or recovery only in the limit may have different optima. The labels needed depend on the target. For a single repeated-coordinate evaluation of the unrelabelled form, merging slots is precisely what enforces equality of directions.

## SIDE-057 · Intermediate geometries by noisy classical feedback

Consider one encoder with two independent fair signs and a decoder knowing the binary address. Before its one-bit reply the encoder receives a random signal conditional only on the address. For nonnegative address weights a,b and conditional signal densities f0,f1 the optimal weighted bias is

    integral max(a f0(t), b f1(t)) dt.

For each signal, the two absolute correlations sum to at most one by the classical sign argument, even if the decoder also sees the signal. Reporting the locally more valuable sign attains the integral without giving the decoder the signal.

For 1<q<infinity set H(t)=(1+t^q)^(1/q) on positive t. Use f0(t)=H''(t), f1(t)=t H''(t). Both are nonnegative. The first integrates to one by the endpoint derivatives 0 and 1. For the second, t H'(t)−H(t)=−(1+t^q)^(1/q−1) rises from −1 to 0. Splitting the integral at a/b gives exactly

    b H(a/b) = (a^q+b^q)^(1/q).

Zero weights follow by continuity. Thus the support function equals that of the local ℓp ball for 1/p+1/q=1. The endpoints are no feedback and perfect feedback respectively for p=1 and infinity. For q=2 the densities are (1+t²)^(-3/2) and t times that density. This classical side channel reproduces the V56 single-site entangled optimum for every prior. It consumes address information and does not simulate general quantum correlations. Exact smooth interior norms require more than finitely many signal values in this model since a finite maximum sum is piecewise linear.

**Finite implementation.** Choose points (x_j,y_j) on the positive ℓp arc ordered from (1,0) to (0,1). The successive drops in x and rises in y are the two conditional probability lists. The ratio of rise to drop decreases by concavity, so the maximizing choices take y increments first and x drops afterwards. Telescoping gives the maximum of a x_j+b y_j. A mesh with consecutive coordinate gaps at most ε therefore loses at most ε(a+b). The diagnostic uses four rational points on the circle. No claim is made for correlated multisite optimization.

## WIDTH-057 · Beyond consecutive runs

Let m be the minimum dimension spanning a nonzero evaluation of a real n-slot multilinear form. Expand a witness in a basis of its m-space and keep a nonzero word. Every basis symbol occurs by minimality. At each cut count symbols present on both sides. Let w be the maximum such count for this word. Then with t=m−w the sum of consecutive ranks satisfies

    sum r_j ≥ 2^t + n − t.

Indeed take the cut immediately after the j-th distinct symbol finishes its last occurrence for 1≤j≤t, plus the initial cut for j=0. Exactly j symbols occur only on the left. If u occur on both sides then m−u symbols are exclusive to one side. The V52 diagonal minor gives rank at least binomial(m−u,j)≥binomial(t,j). Explicitly keep the shared directions fixed in a variable basis, assign j of the exclusive directions to the left and the complement to the right. Every diagonal evaluation is a nonzero polynomial since a basis permutation restores the witness. Their product times the basis determinant is nonzero somewhere. Cross evaluations omit a direction and vanish. Sum over the selected cuts and count one for each remaining cut.

Every shared symbol costs a repeated occurrence, so w≤n−m. Without any ordering assumption one may therefore use t=max(0,2m−n), since the bound increases with t. In particular n≤(2−δ)m guarantees exponential growth for fixed positive δ. The stronger witness-dependent statement also applies to long words with few simultaneously shared symbols. Under the earlier first-gap triangular bound the same lower bound applies to twice the hidden state count. For n≥2m the length argument alone gives only n+1. The unrestricted exponential question remains open.

### Reproduce

Run python3 diagnostics/check57.py with the standard library. The 232 cases comprise six searches, 126 held-out comparisons and 100 finite channel comparisons. The general claims are proof drafts. Numerical checks do not certify the analytic arguments or establish novelty.
