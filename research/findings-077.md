# V77 · Same exact deadlines, different accuracy

DELAY-077. Draft for independent review. Continues V76 under arbitrary noiseless binary questions. No priority or Lean claim.

## Family and exact access

Let n≥3, B=2^b with b≥1, and 0<a<B odd. Give each n-bit label x exactly B+a copies for even parity and B−a copies for odd parity. Draw a state uniformly among the N=2^n B distinct copies. Identify the entire state within d=n+b questions. At time t each occupied transcript therefore has exactly L=2^(d−t) copies.

Every proper projection onto s bits is uniform, since flipping any omitted bit interchanges the signs. Its optimal exact deadline is s by reading the label bits and indexing the equal-size fibers. These optima may use different trees. The whole label must wait until d since every multiplicity is odd. With one additional question allowed overall, reading the label at n and then indexing the copy within b+1 more questions suffices.

As in V75 take an exponential family on the states, with n statistics Z_j=(−1)^x_j and no nuisance parameters. At zero parameter the scores are Z_j, with full Fisher matrix I by pairwise uniformity. Full reported information for any selected directions along coordinate axes requires the corresponding bits to be readable. Thus neither the full Fisher matrix at zero nor all the exact deadlines determine the accuracy of early reports.

## Two optimal losses from one code

For n≤t≤d let r be the remainder of a modulo L. Among all trees satisfying the recovery budget, the minimum probability of guessing the entire label incorrectly and minimum trace of lost Fisher information respectively are

    E_t = min(r,L−r)/(2B),
    T_t = 2r(L−r)/(BL).

Both minima hold at all these times in the **same tree**. These are averages under the uniform law on copies. The trace statement does not assert a minimum in matrix order.

Proof. Write c_x for the counts in a single transcript cell. The number of mistakes with a best guess is L−max c_x. This is at least half the sum over labels of min(c_x,L−c_x). Indeed if one count exceeds half, equality holds, and otherwise the sum is L. For any one label, summing its distances to the multiples of L over cells bounds below the distance of its total count to those multiples by the triangle inequality. The latter is min(r,L−r) for both parities because L divides B. Sum and divide by N to get the first bound.

By conditional variance, a cell contributes its mass L/N times the sum of within-cell variances of the signs. For two independent labels in that cell, this sum is twice their expected Hamming distance, hence at least twice the probability that they differ. Thus the overall loss is at least

    2/(NL) times the sum over cells and labels of c_x(L−c_x).

For each label the sum over cells is at least r(L−r). To see this, maximize the sum of squares subject to the given total and cap L. Moving units from the smaller of two partial counts to the larger until one is zero or full increases the sum of squares. This leaves at most one partial cell, with remainder r or L−r, or none if r=0. Summing proves the trace bound.

For attainment, order all copies by numerical label and then copy index. Ask successive bits of the zero-based index, most significant first. Each pair of consecutive labels 2j,2j+1 differs in one bit. Its 2B copies start on an L-boundary. Only one cell per pair can be mixed, with counts r and L−r in some order when r>0. All preceding inequalities are equalities. This algorithm requires permission to ask the index bits. It does not imply the same rate for V71's restricted oracle.

## What an exact deadline misses

Take n=3, B=1024, d=13. For a=1 and a=511 all individual bits and pairs have identical laws and the same earliest exact times. Each full label has exact deadline 13. At time three the respective optimal error probabilities are 1/2048 and 511/2048. The respective losses in trace are 1023/524288 and 262143/524288 out of a full trace of three. At time four the errors coincide at 1/2048 and trace losses coincide at 511/262144. They continue to agree through time 13 because 511 is congruent to −1 modulo every subsequent cell size. Neither population is an empirical model of a physical system.

More generally, with b≥2, the pair a=1 and a=B/2−1 gives an unbounded ratio B/2−1 of positive optimal errors at n, with identical profiles from n+1 onward. Proper marginal statistics and exact access times alone cannot even approximate that early error uniformly within a constant factor.

## Checks and handoff

Run python3 diagnostics/recovery77.py for the example and python3 diagnostics/check77.py for 480 code replays and four independent exact optimizations over unrestricted equal-size partitions. The latter use distinguishable copies and direct pairwise Hamming distances. At one chosen time any such partition is realizable by coding the cell and then the position. The smaller optimization instances also check the variance identity without using pairwise uniformity.

Review the difference between label prediction and state identification. An open extension is to determine when each time's optimal partition can be nested in one tree for general multiplicity tables. The adjacent pairing used here need not be available in V76.
