# V80 · Pairwise optimal measurements can fail to form a sequence

FLAG-080. Draft for review. Continues V78–79 with full capacity, a single fixed statistical model and noiseless arbitrary questions.

## A four-bit witness

Take x uniform on 0 through 15 in binary. Write χ_q(x) for the sign of the parity of the bitwise intersection with mask q, with even positive. Use the exponential family with centered scores √w_q χ_q at zero for the following six parameters.

    q       1   7   9   10  11  14
    w_q     3   2   2    1   2   2

The objective is trace of Fisher information in this parameterization. There are no nuisance scores. Full trace is 12. Require exact identification in four questions. Write I_t for the trace after t answers. The separate intermediate optima are (3,6,9). Every two can be attained together. The attainable triples obey

    I_1 + I_2 + I_3 ≤ 17.

Here are three witnesses. Ask the parities in order, then distinguish the two remaining states by any separating bit.

    masks      traces       loss relative to separate optima
    1 10 9     3 6 8        0 0 1
    1  7 9     3 5 9        0 1 0
    7  9 1     2 6 9        1 0 0

Consequently for any nonnegative deadline weights the minimum weighted shortfall equals the smallest weight. To see the lower bound multiply the sum of the three nonnegative shortfalls by that smallest weight. The table shows equality. Randomizing the strategy independently of x and recording its choice also cannot beat this bound. This statement concerns this objective and exact recovery budget.

## Certificate valid even for nonlinear adaptive observations

For a transcript cell C put

    v(C) = Σ_q w_q (Σ_{x in C} χ_q(x) / |C|)².

By the conditional score identity I_t is the mean of v(C_t(x)) over x. XOR translation multiplies each inner sum by a sign and preserves v. Translate the cells along any single state's path to contain zero. Full capacity forces sizes 8,4,2 and the cells must nest. Exhausting the cells containing zero gives the following complete maximizers.

    size   peak    maximizing cells
     8       3     {0,2,4,6,8,10,12,14}
     4       6     {0,4,10,14} or {0,6,11,13}
     2       9     {0,6}

The first four-point choice meets the eight-point requirement but excludes the optimal pair. The second contains that pair but cannot lie inside the optimal eight-point cell. This already rules out a chain of maxima. For the quantitative bound, given each of the 455 four-point cells through zero, maximize the outer and inner values separately subject to containment. The maximum sum of all three values is 1088/64. Averaging the path inequality proves the claim. This upper bound allows the best path to depend on the state, so it remains valid even when paths cannot be assembled into one tree. The table supplies global attainers.

For verification, enumerate the 6435, 455 and 15 cells respectively. Compute 64 v(C) by the displayed integer-scaled formula, or by summing K(x XOR y) over ordered pairs in C and multiplying by 64/|C|², where K(z)=Σ_q w_q χ_q(z). The second implementation maximizes from pairs upward. The proof uses finite enumeration and is not a Lean certificate.

## Discovery and relevance

The discovery search used parity subspaces. Asking a basis of a subspace retains exactly the total weight of masks in that span by character orthogonality. Searching for incompatible optimal subspaces supplies candidates. This alone would not have excluded nonlinear strategies. The cell test removes that restriction for this witness.

Run python3 diagnostics/recovery80.py to audit the fixed weights and separately generate another affine candidate using a seeded search. The second candidate is exploratory. Run python3 diagnostics/check80.py for the pair-similarity computation and all three strategies.

V79's full-capacity result for exact targets takes a prescribed cumulative partition at each deadline. Here we may choose among competing optimum partitions. Pairwise tests can use different choices for the middle time. The distinction between fixed requirements and incompatible choices explains why the results coexist.

Handoff. Investigate when a path through one state suffices to construct an optimal global tree. Translation symmetry is enough to move the path but may fail to supply disjoint cells. Determine what extra structure makes the local bound exact.
