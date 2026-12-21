# V69 · Candidate counts control split quality

WEIGHT-069. Draft for review, conjectured in the registry. No Lean or priority claim.

For V66's noiseless balanced binary partition of 100 slots up to complement, 17 free bits suffice to attain the optimal worst case of 96 adaptive entry queries. V67's main signed 128-bit array shrinks from 32 MiB to 2 MiB. Weights, binomials and suffix data cost extra.

## Prefix proof

Fix the last slot to zero by complementing. A parity query on other slots can always be made even by adding this anchor. Even entries encode parity by 4 and 0 respectively for even and odd. Keep k initial bits u free, N=2^k. For even n, query each of the next n−k−2 pivots XOR a linear form q·u. Thus each queried pivot becomes known for every u. The final bit is forced by weight if feasible.

With r unassigned bits (excluding the k bits), put j=n/2 minus the weight already specified for u, including u. Write

    c_j = C(r,j)
    f_j = C(r−1,j) − C(r−1,j−1) = (r−2j)c_j/r.

Use zero for impossible indices. The candidate count is m=Σ_u c_j and the signed split is Σ_u (−1)^(q·u) f_j. All masks including zero are allowed because of the pivot. Orthogonality makes the mean square over masks equal to Σ_u f_j². Set B=max |f_j| and L=max_{c_j>0} f_j²/c_j. Then for m≤M a best mask leaves at most

    floor((M + floor(sqrt(min(N B², M L))))/2).

Indeed each term costs at most L times its own completion count. Start at C(n,n/2)/2 and iterate r=n−1−k down to 2. At r=1 every feasible address represents one candidate. For n=100 even intermediate Walsh sums are bounded by N times the row sum, below 2^100. The C++ implementation chooses actual minima.

## Suffix proof

For m distinct addresses in dimension d let P=2^d. The squared imbalances of nonzero masks sum to E=m(P−m) by orthogonality. Take a the largest integer of parity m at most sqrt(E/(P−1)). For even m, if every nonzero mask has absolute imbalance at least a, let h,g be the least integers ≥a congruent to m,m+2 modulo four respectively. Masks hitting an even number of points are the kernel of dotting with the XOR of all points. This is the whole space or a hyperplane. Since the imbalance is m minus twice the hit count, taking absolute values preserves these even residues. Hence

    E ≥ min((P−1)h², (P/2−1)h²+(P/2)g²).

When violated, drop a by two and repeat. The larger child has at most (m+a)/2 points. Pad smaller sets to the cap for existence, then the actual best split does at least as well. Delete any queried pivot coordinate after each answer, which is injective within that answer.

## Checks and boundary

The supplied Codex suggestion of the residue test and k=18 reproduces 43656 after 80 questions and 30 at d=7. With k=17 the weighted caps after 81 questions and down to d=7 are

    22009 11072 5583 2825 1436 734 378 197 104 56 30.

V66's terminal lemma gives 30 → 16 → 8 → 4 → 2 → 1, hence 81+10+5=96. The binary lower bound follows from C(100,50)/2 > 2^95. Dropping the weighted term gives 22232 then 31 at d=7, a failure of that certificate alone. Minimal k is open.

Run python3 diagnostics/check69.py for both vectors and all 65808 nonempty subsets in dimensions one through four. Run g++ -std=c++17 -O3 diagnostics/recovery69.cpp -o /tmp/r69 && /tmp/r69 25. Two structured and 23 seeded shuffled cases all recovered correctly here, 19 in 95 queries and six in 96. These samples do not certify the worst case.

Handoff for review. Check zero-count addresses and padding first. Then estimate L uniformly in r for the rounded V68 algorithm.
