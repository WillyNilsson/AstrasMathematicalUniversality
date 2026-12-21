# V78 · Optimal observations at different times can conflict

NEST-078. Draft for review. In V77 one tree minimized trace loss at all tested deadlines. Here the obstruction comes from requiring later observations to refine earlier ones.

## A model with two competing measurements

Take a uniform state (j,h), with category j in the m-bit cube of size q=2^m, m≥2, and independent sign h=±1. Recover the whole state in m+1 noiseless binary questions. At the uniform point of an exponential family use the scores √w h for 1<w<2 and all q−1 nonconstant parity signs on j. These are centered and orthogonal. There are no nuisance scores. We maximize the trace I_t of reported Fisher information after t questions, the sum of squared norms of conditional mean scores. Full trace is q−1+w. This objective fixes the scale of the parameters. It is not invariant under arbitrary parameter rescaling.

Two strategies are H, read h then the m category bits, and C, read all category bits then h. For each intermediate time t let K=2^(t−1).

    time                    1          2 through m       m+1
    H                       w          K−1+w             q−1+w
    C                       1          2K−1              q−1+w

The first question is best under H. Every later intermediate time is best under C. The following bound holds simultaneously for any one tree. Let α be the squared correlation of the first binary sign answer with h. Then

    I_t ≤ α I_t(H) + (1−α) I_t(C)    for 1 ≤ t ≤ m.

In particular, for any nonnegative weights on the times, maximizing the weighted sum reduces to comparing just these two strategies. The parameter α comes from the same first question for all later times. This does not imply that every deterministic tree lies on the upper boundary.

## Proof

At time one the answer sign is balanced by exact recovery. Each score projects onto that sign since all scores are centered. Bessel's inequality applied to h and the category characters bounds the total captured trace by wα+1−α. Equality at the maximum w forces the first answer to be h up to sign.

At time t≥2 every transcript cell has size L=q/K. Write c_j for its multiplicity of category j, either 0,1 or 2. Let u count singletons and let z be the mean of h on the cell. The paired categories cancel in the sign sum, so u≥L|z|. Orthogonality of characters gives the sum of squared category means including the constant as

    q Σ_j c_j²/L² = q(2L−u)/L².

Dropping the constant and adding the sign term gives cell contribution at most

    2K−1−K|z|+w z² ≤ 2K−1−(K−w) z².

Average over cells. The mean of z² is at least α, since the first answer is a function of every subsequent transcript and conditional expectation cannot decrease its squared norm under refinement. Since K>w this gives the claimed bound. In H every cell has only singletons and fixed sign. In C each category present occurs twice. These attain the table entries directly.

Equivalently the first shortfall divided by w−1 plus any later intermediate shortfall divided by K−w is at least one, where each shortfall uses the separately optimal trace. Sacrificing at most w−1 at the first question can therefore buy q/2−w at time m. This absolute difference grows with the number of score directions. As a fraction of the optimal time-m trace it tends to one half.

## A check small enough to exhaust

For q=4 and w=3/2 the only undominated pairs of traces at times one and two are (3/2,5/2) and (1,3). There are 35 unordered equal first splits and three ways to bisect each child, hence 315 histories ignoring answer labels. Nine maximize the first trace, three the second and none both. The observer retains all past answers. The conflict is about which partition can be extended, not loss of information already learned.

Run python3 diagnostics/recovery78.py for frontier enumeration and python3 diagnostics/check78.py for all 315 histories at three rational weights. Character evaluation is compared with direct category multiplicities and both parts of the bound are checked separately.

Handoff. This model is deliberately symmetric. Investigate which spaces of scores and allowed observations admit a common sequence of optimal partitions. In particular, distinguish a criterion for all-time compatibility from the V76 criterion for simultaneous exact access at one deadline. No general classification is claimed.
