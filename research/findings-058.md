# Round 58 · Learning contractions and detecting false equivalences

Research draft for review. The method uses elementary polarization and the combinatorics of pairings. Matrix identities below follow from classical symmetric functions and Cauchy–Binet. No priority claim, hardware test or formal verification.

## SYNTH-058 · Learning a formula from values

V57 searched for partitions of a fixed tensor power. Here a program sees an input order h and a callable returning an exact scalar on sparse real tensors. It may use repeated tensor products, arbitrary port permutations, contraction of any two indices by equality and rational linear combinations. Disjoint sums of coordinate spaces are available as sparse inputs. The program does not implement arbitrary direct sums of intermediate programs or invent new primitives. Its outputs are expression graphs, not claims about the most efficient evaluation order.

The oracle computes V57's calibrated score D_s M_s using its monomial algorithm. The learner has no access to the labels or s. Its promise is a dimension-independent linear combination of complete pairings of k copies with k at most six and nonzero value on the coordinate unit. It infers k by doubling that input and comparing the ratio with powers of two. This tests degree under the promise only. It then generates every perfect matching on hk ports, including loops within a copy and pairings of different slot types. It identifies matchings related by renumbering copies while keeping slot order fixed.

**Coefficient recovery.** Let G be one such matching. Give each edge a distinct coordinate. For vertex i let X_i be the coordinate unit tensor at its incident edge numbers in port order. Ask the oracle f for

    Δ_G f = Σ_{S subset [k]} (−1)^(k−|S|) f(Σ_{i in S} X_i).

For a matching H the corresponding polynomial sums products of entries over all assignments of coordinates to edges. Expanding the alternating difference cancels every term omitting any X_i. Exactly k factors remain, so the surviving choices are bijections between vertices of H and the indexed test tensors, even when some X_i coincide. Two ports have equal assigned coordinates precisely when paired in G. The surviving bijections are exactly isomorphisms from H to G. Thus Δ_G f divided by the number of vertex automorphisms of G gives its coefficient.

This proves both recovery and linear independence of the orbit representatives in common dimension at least hk/2. With the promise of universal coefficients the output then evaluates correctly also in smaller dimensions. In particular two expressions within this family are universally equal precisely when their collected orbit coefficients agree. A differing coefficient guarantees a separating input among the subset queries. Sufficiency of hk/2 does not imply necessity. For small fixed dimensions extra identities can hold. Without a pairing promise a finite query transcript alone does not certify the result.

The promise holds here because the symmetric projection expands into an average of permutations linking two groups of s copies along like slots. The search did not require these restrictions. It uses two initial calls and 2^k per orbit. Enumeration still grows rapidly.

| h | inferred k | raw matchings | orbits | nonzero coefficients |
|---:|---:|---:|---:|---:|
|2|4|105|12|2|
|2|6|10395|44|3|
|3|4|10395|504|4|

For a matrix F write G=FFᵀ and p_j=tr(G^j). Translating the returned diagrams into traces gives

    S_2 = (p_1² + p_2)/2
    S_3 = (p_1³ + 3p_1 p_2 + 2p_3)/6.

For three slots, if G_i is the Gram matrix of the flattening separating slot i, the result is

    S_2 = (‖F‖_F^4 + Σ_i tr(G_i²))/4.

The human translation generalizes to arbitrary h. Average over the subsets of slots swapped between two copies. Each contraction is the squared Gram Frobenius norm of the corresponding flattening, and complementary subsets have the same value. Thus the two-copy measurement averages the purities of all bipartitions after unit normalization. It includes nonchronological partitions, so alone it does not determine the rank profile in A.

## EQUIV-058 · A false universal rule with an exact domain

The program tests which single active contraction can replace the whole third matrix moment on all 16 binary 2 by 2 matrices. It retains only p_1 p_2. Searching identity matrices in increasing order gives the first failure at I_3, with 9 versus 10. The following explanation is an analytic deduction after the search.

    S_3 − p_1 p_2 = (p_1³−3p_1 p_2+2p_3)/6
                  = Σ_{i<j<k} λ_i λ_j λ_k
                  = Σ_{|I|=|J|=3} det(F[I,J])²,

where λ are eigenvalues of G. Expand the cube to get the elementary symmetric polynomial, sum the principal minors of G via its characteristic polynomial and apply Cauchy–Binet. Therefore the proposed shortcut is exact precisely for real matrices of rank at most two, regardless of dimensions. The discrepancy is nonnegative. It measures squared volume contributions of triples. This is a classical identity applied to the generated conjecture. The code checks the determinant residual on every binary 3 by 3 matrix in addition to the oracle checks.

## PRODUCT-058 · When noisy feedback composes

Use the V56 parity task with any joint binary address law p. Conditional on the entire address, site i receives an independent signal drawn from a channel depending only on its own address. The independent pairs of input signs are independent of all signals and addresses. Encoders send one bit each. Classical shared randomness is independent of the experiment. No extra intersite communication is allowed.

Let v_i(b) be the expectation conditional on local address b of the absolute correlation of the reply with sign b at the given signal. The bias is bounded by Σ_a p(a) Π_i v_i(a_i). Indeed reveal signals and coins to the decoder. Conditional on them and the address, sign pairs are independent. For a fair sign X and a bit M in ±1, the mean absolute posterior bias E|E[X|M]| equals |E[XM]| by summing the two opposite signed masses. The posterior for the desired product factors, and independence of signals conditional on addresses gives the bound after averaging. Condition on shared coins throughout and then maximize.

For each site the support at nonnegative weights u,v is the V57 integral of max(u f0, v f1). Coordinate selection by the larger term attains it with positive correlations. Taking the product of those replies needs no signals at the decoder. Equivalently optimize the multilinear bound one site at a time from a global maximizer over the compact positive unit balls, replacing each maximizer by an attaining selector without decreasing the objective. For V57 channels the effective local balls are ℓp_i, with conjugate q_i used in the densities. Thus the q_i=2 channels reproduce the proposed V56 entangled optimum for every joint address law under these assumptions. The comparison depends on V56's quantum result. It is an equality of task values, with address information consumed.

**Dependence changes the answer.** Give two sites the same fair address bit. With independent q=2 hints the bias is 1/2 by the norm of diag(1/2,1/2). Instead draw a single q=2 hint given the bit and send the identical hint to both sites. Each local channel is unchanged. Both choose the same most likely coordinate. They get unit bias when right and zero when wrong, yielding bias 1/√2. This is optimal since conditional on the hint the two correlation vectors have ℓ1 norms at most one, so the weighted diagonal product is at most the larger posterior probability. The success probabilities are 75% and about 85.36%. The diagnostic uses a finite rational approximation separately, with the same dependence effect. It checks all 81 weight tables with entries 0,1,2 under independent hints and all nine diagonal tables under shared hints.

## CORE-058 · Moving the rank bound to a subsequence

Consider a nonzero multilinear form of witness dimension m on n slots. Freeze any subset of slots at fixed vectors and keep l ordered variable slots, obtaining a nonzero form of witness dimension b. Put t=max(0,2b−l). Then the sum of the original consecutive ranks is at least

    2^t+n−t.

For each cut of the smaller form choose the original cut just after that many retained slots, with the initial cut at zero. These cuts are distinct. Fixing the omitted arguments contracts the two sides separately and cannot increase matrix rank. Apply WIDTH-057 to the smaller form and count one for each unused cut. One can also use its witness overlap version. There is no general guarantee b=m after freezing.

At maximal overlap the rank at the overlap cut itself can be one. Take the product of two determinants on two consecutive groups of m slots in R^m. A nonzero word must use every basis vector in each half, so w=m. The middle flattening is an outer product. Yet freezing the second determinant on a basis leaves the full first determinant and forces the sum bound 2^m+n−m. The same freezing argument works for every interleaving of the two groups. Thus this condition handles some long forms that the length bound alone misses. It does not settle the unrestricted exponential problem.

### Reproduce

Run python3 diagnostics/check58.py alongside check57.py using the standard library. The 615 cases include three synthesis summaries, nine signed comparisons, one shortcut search with failure, 512 determinant identities and 90 channel comparisons. These checks are separate from mathematical proof.
