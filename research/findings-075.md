# V75 · When must statistical information arrive late?

REFIT-075. Research draft for independent review. This connects V67's projection formula to V74's trees. The statistical experiment is a local model on the V73 points, distinct from the original entry oracle.

## An exact timing criterion

Take 2^d equally likely states at a regular point of a positive finite probability model. Let s be a centered parameter score, U the span of centered nuisance scores, r=s−P_U s the efficient score. For the transcript after t binary questions let P be conditional expectation onto its cells. With nuisance effects allowed to refit, reported efficient Fisher information is

    J = min_{u in U} ‖P(s−u)‖² ≤ ‖Pr‖² ≤ ‖r‖².

Equality throughout holds exactly when r is constant on each cell. Necessity follows from orthogonal projection. For sufficiency, Pr=r implies r is orthogonal to PU by self-adjointness, so refitting removes no further component. This uses the finite score identity of V66 and works even when the reported nuisance scores lose rank.

Every tree recovering all states within d binary questions is a full tree of depth d. Thus at time t each cell contains 2^(d−t) states. For each distinct value a of r write m_a for its multiplicity. Full efficient information at t requires that 2^(d−t) divide every m_a. With arbitrary binary questions this suffices. Partition each level set into blocks of that size, encode the block with t bits and then the position within the block. The earliest possible time in an optimal unrestricted tree is therefore

    d − min_a v₂(m_a),

where v₂ counts factors of two. This includes the constant score case. Restricted measurement families retain the lower bound. One odd multiplicity delays full information until the very last bit, even if r takes only a few values.

More generally, with arbitrary questions and total budget D ≥ d, full information by a fixed time t ≤ D is possible exactly when

    Σ_a ceil(m_a / 2^(D−t)) ≤ 2^t.

Indeed each occupied transcript must have a single score value and fit its remaining capacity. Grouping by score and assigning one t-bit prefix per block achieves the bound. Pad short branches as needed. This is a joint constraint on identification and statistical sufficiency.

## An experiment on the same recovery problem

Use p(x) proportional to exp(θ x₀ + η x_l) on the 64 V73 points, evaluated at θ=η=0. The target is θ. The nuisance is η. The full efficient score is x₀−E[x₀ | x_l] because centered functions of one binary variable span its nuisance direction. For l=1 the four score multiplicities are 19,17,16,12. For l=3 they are 19,17,14,14. Both require all six questions in any depth-six tree to retain full efficient information. With a seven-question budget, reading x₀ and x_l first achieves full information by time two, then reading the other five coordinates identifies the point. The time-two optimum is exact because there are four distinct values. Here ordinary coordinate questions already attain the unrestricted timing bound.

## A reversal at the first question

Search all first questions of the form q·x XOR x_i x_j with i<j and q using at least one other coordinate. These are precisely the nonlinear parity forms induced by the V74 changes. Keep balanced splits, deduplicate unordered partitions, then search each half for five ordinary parity levels. All 404 distinct balanced partitions admit the continuation. This is an enumeration within the stated language.

For a balanced first question write c_l for the number of x_l ones in the yes cell minus that in the no cell. The two conditional means of the centered score are ±c_l/64. With η fixed, information is c₀²/4096. With η unknown it is the same when c_l=0 and zero otherwise. The space of centered functions on two reports has dimension one, so any nonzero reported nuisance direction absorbs the target. This statement concerns local estimation from the first report alone.

* For l=1 the three raw maxima all have |c₀|=17 and c₁≠0. They drop from 289/4096 to zero after refitting. Of 404 partitions, 138 have c₁=0. Their best has |c₀|=15, giving 225/4096. One such question is x₀ XOR x₄ XOR (x₂ AND x₄).
* For l=3 there are 33 ones in the whole population. Every balanced first question has c₃ odd. Thus even unrestricted optimal recovery trees give zero efficient information at the first step. This does not imply zero information about the state or zero information at later steps.

These comparisons are retrospective on a specified instance. There is no claim of typical behavior or new statistical theory.

## Checks and handoff

Run python3 diagnostics/recovery75.py to enumerate and python3 diagnostics/check75.py for independent rational two-cell projections and exact multiplicities. Review the equality condition under rank loss. The open algorithm question is which restricted observers attain the block bound. The representation search can now target a specified information deadline alongside exact recovery.
