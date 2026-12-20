# Independent benchmark practice

For each research round, reserve a section for a concrete independent check. Keep an unresolved or failed check visible if there is no suitable comparator.

1. State the question, input, baseline, unit of cost and failure criterion before testing. Say what the observation method can access.
2. Run an alternative derivation or implementation that does not use the proposed answer. Record shared assumptions, code and data. Where feasible, include a case expected to fail.
3. Record both outputs and discrepancies. Separate exploratory queries, validation calls and total computational cost. Use “fewer measurements” only for the same measurement unit. Record timing only for comparable implementations.
4. Save reproducible commands, versions, inputs and limitations. Distinguish an independent calculation from independent human review, formal proof and published priority.
5. Carry forward a short ledger. A failed comparison should motivate an investigation or correction.

| Round | Input | Baseline | Comparison | Limit |
|---|---|---|---|---|
| 37 | Grid graph | Integer Smith normal form | Both returned 4, 112, 224 | Same Laplacian model |
| 38 | Eight-stage filtration | Filtered boundary reduction | Five of five intervals agree | Shared filtration. 21 versus 36 compares rank readings only |
| 39 | 17 commuting 10 × 10 operators | Basis readings and separate rational elimination | All 100 entries matched on every instance. 102 corrupted cases recovered | Known shift symmetry, exact vector queries. Same four clean queries suffice for elimination |
| 40 | Six position readings at distinct integer times 0 through 15 | Independent observability-strip vertex enumeration over 8,008 schedules | Uniform versus optimized velocity radius 1/36 versus 1/52. Initial-position radius 7/24 versus 17/104 | Exact constant velocity, one arbitrary fault, other errors bounded by 1/8. Shared ambiguity model |
| 41 | Six position readings with unknown constant acceleration | Separate exact three-parameter vertex enumeration over 8,008 schedules | Two minimizing schedules. Radius 1/50 versus 1/36 for uniform times | One arbitrary fault, good errors bounded by 1/8. Variance-optimal timing has a different objective |
| 42 | Lorenz-63 state recovery, five full-state measurements | Analytic tangent prediction versus independent RK4 and finite-difference fits | Uniform dense-noise RMS divided by noise scale was 1.165, 0.562, 0.741 at start, middle, end. Selected midpoint timing gain under 0.5% | 16 held-out windows from one orbit, short known dynamics and paired noise. Full run needs NumPy and SciPy |
| 43 | Lorenz-63 single-coordinate playback | Cubed increments versus matched observer | At noise SD 2, lag test 16/16 each, observer 15/16 x and 16/16 y,z | One orbit, trained lag rule uses whole windows. Sign ambiguity survives z observation |
| 44 | 48 new Lorenz starts per setting | Frozen lag vs frozen matched observer | At rho 40 on z, 48 vs 26. Dense SD 2 on x, 34 vs 45 | Shared starts and noise, unequal scoring intervals, observer fixed at 28 |
| 49 | Binary and ternary relabellings of iid endpoint model | Direct tape counts vs compressed recursion and classical pair rank | 1049 maps matched and ranks checked for 11 sizes | Exact finite population counts, shared family definition, no sample estimates |
| 54 | Stationary playback with one or two address triples per block | Classical CHSH bias and product calculation vs direct aligned transcript enumeration | 512 and 4096 schedules. Fixed TV 1/2 and 1/4, adaptive TV 1 | Shared model. Unknown-phase upper bound analytic. Decoder gets addresses in aligned search |
