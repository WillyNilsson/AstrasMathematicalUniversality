# V79 · Compiling simultaneous information deadlines

DEADLINE-079. Draft for independent review. Continues V75–78 with arbitrary noiseless binary questions. No priority or formal verification claim.

## One test across targets and time

Take N finite states and D questions. At each time t from 1 to D require the exact values of any list of functions. Require state identification at D. Let P_t partition the states by the tuple of everything due by t, with P_0 the single block and P_D the singleton partition. Old requirements remain known. A code is an injection into D-bit words, with shorter branches padded. Its t-bit prefixes must refine P_t. Conversely any such code is implementable by asking successive bits.

Give each final singleton demand one. For each block C at time t compute

    b_t(C) = ceil( Σ_{B in P_(t+1), B contained in C} b_(t+1)(B) / 2 ).

Feasibility is exactly b_0=1. Each occupied prefix at t lies inside one block and has at most two children, proving necessity by backward induction. For sufficiency pair the already constructed children within C, allowing a last unpaired child. Attach distinct bits to siblings. All earlier requirements are constant inside C. Repeating to the root gives the code. This works for simultaneous properties and for deadlines on efficient scores via V75, with each required score fixed in advance.

If N=2^D every depth-t prefix contains 2^(D−t) states. Feasibility is then equivalent to divisibility of every cumulative block size by this number. Under these tests backward induction gives b_t(C)=|C|/2^(D−t) with no rounding. Thus if each cumulative deadline is individually possible they all fit together. The qualification matters. V76 exhibits properties each accessible separately whose joint values fail the divisibility test. V78 asks for optimal trace, which allows choices among several possible partitions.

## A minimal conflict of any length with one spare question

For k≥2 use N=2^k and D=k+1. Split the states into blocks A_i for 1≤i<k of sizes 2^(k−i), except that A_(k−1) has size one instead of two. Three further states remain. At time i<k distinguish A_1 through A_i as separate blocks from the remaining states. At k distinguish every A_i and the three remaining states separately. At k+1 identify every state.

With all requirements active, after each early split the remaining states occupy a single prefix. The next split needs one child for the peeled block and one for the remainder. At time k the three remaining states require three children. This fails.

Dropping any one of the k requirements suffices.

* Drop time k. The last three states fit into the four words remaining below their prefix.
* Drop time k−1. Four prefixes at k accommodate the singleton A_(k−1) and the last three states.
* Drop time i<k−1. At i+1 the four available prefixes can hold A_i in one (capacity 2^(k−i)), A_(i+1) in another and the remainder in two. At each subsequent peel, two prefixes give four children. Use one for the peeled block and keep two for the remainder, discarding unused capacity. The final three states fit in four children at k.

All peeled blocks fit their final identification budgets. Consequently even checking every proper subcollection of deadlines can miss a conflict. Granting slack does not invalidate an existing strategy. It enlarges the class of separately feasible requirements, making isolated tests insufficient.

For k=3 the population is eight states. At one question distinguish four states from four, at two separate one more from the second four, at three distinguish the three remaining individuals. Every pair of these requirements is feasible within four questions. The triple fails.

## Checks and handoff

Run python3 diagnostics/check79.py. A top-down search enumerates root questions independently for 1364 schedules with 2–6 states and two binary targets due at times one and two, followed by identification at three. Label complements are fixed by the first state. Another 42 cases check the chain and all single deletions for k=2 through 8. Positive codes are replayed. Run python3 diagnostics/recovery79.py for the deletion counts.

A failed design put all surplus states in the first block. For k=4 that gives sizes 11,1,1 plus three singles. Even dropping the first deadline fails because the 11 states use two of four prefixes at time two and the singleton uses one, leaving only one for the same downstream obstruction. The distributed sizes above repair this.

Handoff. For optimization there can be many locally optimal partitions. Test whether all pairs of times can admit optimal refinements but no global chain, even at full capacity and with one fixed Fisher objective.
