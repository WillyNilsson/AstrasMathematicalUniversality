# Round 45 · How long can time direction remain hidden?

Research draft for review. No novelty or Lean verification claimed. The argument uses finite-dimensional linear representations of word probabilities. The natural literature comparison is with equivalence bounds for weighted automata and reversibility tests for hidden Markov processes. A priority review remains open.

## WINDOW-045 · A finite test for reversal

Write p(w)=α M_w β for a finite alphabet and real d-dimensional representation, where M_w is the ordered product of symbol matrices and the empty product is I. Assume αβ=1. For a stationary edge-emitting sensor M_a(i,j) is the joint probability of symbol a and next state j given i, α is stationary for T=Σ M_a and β is the ones column. The upper bound needs only the linear representation. Write r for word reversal.

**Claim.** If p(w)=p(rw) through length 2d−2, the identity holds at all lengths. A first discrepancy at length n therefore certifies d ≥ ceil((n+2)/2). This concerns exact laws. It supplies no uniform sample size for statistical detection.

**Argument.** Use paired columns z_u=(M_uᵀ αᵀ, M_{ru} β) in dimension 2d and the nondegenerate alternating form

    B((x,y),(s,t)) = xᵀt − yᵀs.

Then B(z_u,z_v)=p(u rv)−p(v ru). Appending a symbol acts by A_a=diag(M_aᵀ,M_a), so B(A_a x,y)=B(x,A_a y). In particular B(A_a x,x)=0.

Let V_k span z_u for |u|≤k. It starts at dimension one and V_{k+1}=V_k+Σ A_a V_k. Once growth stops, the space stays fixed. The hypothesis gives B=0 on V_{d−1}, so this space lies inside its orthogonal complement and has dimension at most d. If growth already stopped we are done, since every z_u lies there. For d=1 the matrices are scalar. Otherwise dimensions must have increased by one per step to d. Put V=V_{d−1} and U=V_{d−2}. Then V equals its orthogonal complement and U has codimension one in V.

For each a the alternating form B(A_a x,y) on V vanishes whenever either argument lies in U, since A_a U lies in V. It factors through a one-dimensional quotient and is therefore zero. Hence A_a V lies in V. All z_u now lie in V and pairing with the empty word proves the claim.

## RANK-045 · What the first possible signal must look like at the limit

Suppose d≥2 and the first discrepancy occurs exactly at n=2d−2. Form the matrix

    G(u,v)=p(u rv)−p(v ru),   |u|=|v|=d−1.

**Claim.** G has rank exactly two. This yields a falsifiable additional constraint on explanations with the smallest possible dimension for this even delay.

Indeed V_{d−2} has dimension at least d−1 by strict growth (earlier stabilization would force reversal). It pairs to zero with V_{d−1} by the shorter identities. Hence V_{d−1} lies in its orthogonal complement of dimension at most d+1. The pairing on V_{d−1} factors through V_{d−1}/V_{d−2} of dimension at most two. The exact-length words span this quotient. G is nonzero and alternating, so a nonzero two-by-two minor forces rank two.

Consequently any pivot G(i,j)≠0 reconstructs all entries from just two rows by

    G(u,v) = [G(i,u)G(j,v) − G(i,v)G(j,u)] / G(i,j).

This follows by expressing each vector in the two-dimensional quotient in the pivot basis. For m half-words the two rows have 2m−3 distinct off-diagonal entries up to sign. This is a count of exact gap queries assuming a known pivot. Finding the pivot or estimating small probabilities may cost much more. It connects a memory lower bound to restricted information recovery.

## DELAY-045 · Sharp binary examples with reversible hidden dynamics

For every d≥3 construct two strictly positive symbol matrices as follows. Number coordinates from zero. Let s_0 be the all-ones vector, and s_j for j≥1 have j leading ones, then −j, then zeros. These orthogonal columns have squared norms h_0=d, h_j=j(j+1). Put E_ij=s_i s_jᵀ, D=8d⁴, and

    C = Σ_{i=0}^{d−3} (E_{i,i+1}+E_{i+1,i})
    M_0 = E_00/(2d) + (C + E_{d−2,d−1})/D
    M_1 = E_00/(2d) + (−C + E_{d−1,d−2})/D.

Each correction has magnitude below 2d³/D entrywise. Their sum with the two baseline terms gives a symmetric stochastic T because both indices of the last edge are positive. Uniform initialization makes the hidden Markov chain stationary and reversible. A fresh random draw given a transition i→j selects symbol b with probability M_b(i,j)/T(i,j).

Expand p(w) with uniform α and β=1. By orthogonality only paths of indices starting and ending at zero contribute, with adjacent steps or loops at zero. These indices are basis directions, distinct from physical states. Before 2d−2 steps no contributing path can visit d−1. All other terms use symmetric matrices after deleting the last edge, so reversal gives equal probabilities by transposition.

At length n=2d−2 exactly one index path can reach the last index and return. It climbs straight up and down. Its two central symbols must be 01. The word with d−1 zeros, then a one, then d−2 zeros has positive gap

    δ = h_0 h_{d−1} (Π_{j=1}^{d−2} h_j)² / D^n.

This follows from E_ij E_jk=h_j E_ik and α E_00 β=d. Reversal has central pair 10 and cannot use this path. Each other word with unequal middle symbols has absolute gap δ, since only the signs of the outer factors change. Equal middle symbols give zero. Thus total variation at that length is 2^(n−2) δ. Increasing D makes the signal arbitrarily weak while retaining the same delay. Strict positivity gives ergodicity and hence eventual detection from long-run word frequencies for each fixed model.

### Output resolution

For d=2 binary output is always reversible in stationarity, by the upper bound and equality of 01 and 10 from stationarity. Three output symbols suffice with two states. Let the next state be a fresh independent fair bit and label edges 00,01 by 0, edge 10 by 1 and edge 11 by 2. Then probabilities of 01 and 10 are 1/8 and 2/8. One state always gives iid outputs. Thus the minimal numbers of states for asymmetry are three for binary and two for any alphabet of size at least three allowing unused labels. Splitting a label independently gives full alphabet support. For real readings one can encode each label in a disjoint interval with independent continuous noise. The upper bound also applies to measurable edge-output kernels by taking matrices for measurable sets as letters and testing cylinder rectangles.

## LIFT-045 · Where the arrow enters

The round 44 witness already has reversible hidden dynamics. In A,B,C order its transition rows are (½,0,½), (0,0,1), (½,½,0) and its stationary weights are (2,1,2)/5. Each edge has equal stationary flow in both directions. The readout assigns 1 to AA, AC and CB, and 0 to BC and CA. In particular crossing AC in reverse changes the reading. This gives Pr(0011)=3/40 and Pr(1100)=1/20 despite path reversal symmetry of the hidden states.

An explicit invertible realization for both families uses the two-sided stationary Markov path X and an independent two-sided iid uniform edge tape U. Advance both by the left shift F. Reflect vertices by X'_t=X_{−t} and edges by U'_t=U_{−t−1}. This involution R preserves the law by detailed balance and satisfies RFR=F^{-1}. The reading at t uses X_t,X_{t+1},U_t. Reflection swaps the endpoints of that edge. Any symmetric edge rule therefore gives reversible readings, whereas the directed rules above can distinguish orientation. This realizes the output law on a reversible extended space. It uses infinite path storage and an orientation-dependent readout. It does not construct a finite closed device with a reversal-invariant measurement producing an arrow. Such a device at reversal-invariant equilibrium would contradict invariance of the observed law. No thermodynamic conclusion follows.

## Checks and cadence

Run python3 diagnostics/check45.py using only the standard library. The script uses integer weights in the original state basis, enumerating binary words for d=3 through 7 up to the bound. It checks positivity, stochasticity, hidden symmetry, shorter gaps, pivot reconstruction, the witness gap and the total absolute gap. It also checks two encodings of fair-bit edges and all 243 five-state-position paths in the round 44 example. Counts use one case per word, encoding or hidden path. These are targeted consistency checks. No external performance benchmark this round. Plan one around round 49, sooner for a concrete empirical prediction.
