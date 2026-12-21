# V82 · Learning a graph from first questions and predicting later conflicts

TRANSFER-082. One connected research round building on V67, V75, V80 and V81. Draft for review, with no novelty or formal verification claim.

## A · What the translation preserves

Assume N=2^d ≥ 4 uniform states with centered real score vectors s_i. Measure Fisher trace in fixed coordinates without nuisance refitting. Exact recovery in d arbitrary noiseless binary questions gives partitions P into equal cells of size L at each time. Write X_ij(P) for the same-cell indicator, w_ij for the inner product of distinct scores and F for the mean squared score norm. V81 gives

    I(P) = F/L + 2 Σ_{i<j} w_ij X_ij(P)/(NL).

Adding a_i+a_j to an edge changes the internal sum by (L−1)Σ_i a_i for every partition. The same holds for a fractional cover by L-sets with total coverage one at every vertex, using the fractional same-cell indicators. Thus the loss between any two equal-size designs, including a fractional versus integral optimum, is preserved up to 2/(NL). For a temporal sum apply that factor separately at each time. A single cell's score need not be preserved by this operation.

There is a unique representative R with zero incident sum at every vertex. Put W=Σ_{i<j} w_ij, g_i=Σ_{j≠i} w_ij. Then

    a_i = (g_i−W/(N−1))/(N−2),    R_ij = w_ij−a_i−a_j.

Indeed Σ_i a_i=W/(N−1), and the row equations force these values. Centering gives W=−NF/2, so

    I(P) = F (N−L)/(L(N−1)) + 2 Σ_{i<j} R_ij X_ij(P)/(NL).       (1)

## B · Why one cell size suffices

For a uniform random equal-size partition at any fixed 1<L<N dividing N, write p=(L−1)/(N−1) and Y=Σ R_ij X_ij. The mean of Y is zero. For any edge e the joint probability of internal membership with a second edge is p for itself, u=p(L−2)/(N−2) for an incident edge and

    v = p ((L−2)(L−3)+(N−L)(L−1))/((N−2)(N−3))

for a disjoint edge, by counting ordered placements after e shares a cell. The sums of R on those three classes are R_e, −2R_e and R_e. Hence

    E[X_e Y] = (p−2u+v) R_e = p (N−L)/(N−3) R_e.

The positive multiplier proves injectivity on the zero-row-sum space. Equivalently, two graphs give scores differing only by a partition-independent constant at this size exactly when their difference is a vertex sum. Also E[Y²] is that multiplier times Σ R_e². For Fisher traces the mean in (1) determines F. Consequently exact trace values for one nontrivial size determine the value on *every* balanced partition at every size and the entire objective on nested strategies. This does not reconstruct the original score vectors or an unknown state.

## C · Learning the representation

There are N(N−3)/2 independent residual edge coordinates because the vertex-sum map has rank N. Including F gives M=1+N(N−3)/2. By B, M appropriately selected bisection trace values suffice. This many are necessary in the unrestricted score-dimension model for exact prediction of all values. In fact all parameters in an open neighborhood occur. Start with a positive multiple of the orthogonal projection off constants as the centered score Gram matrix. Vary that multiple to change F and add small symmetric zero-diagonal, zero-row-sum perturbations to change R independently. Positive definiteness on the centered space persists. Such Gram matrices are realized by centered scores and finite exponential families. Fewer than M scalar linear readings leave a nonzero direction at any interior point, even when a deterministic selection rule chooses each next partition from previous exact replies.

The program fixes a different coordinate convention for elimination. Use vertex sums to zero the edges incident to the last vertex and edge (0,1). This is uniquely possible since the homogeneous equations give a_i=−a_last for every other vertex, then a_0+a_1=0 forces zero. Use the remaining edge indicators and an intercept. Select independent rows by exact elimination before seeing scores. Recover F from the fitted mean and convert to R. The design enumerates candidate halves, so the query count does not imply polynomial preprocessing. Inputs are exact population trace evaluations for different first questions, not bits from one recovery run.

## D · Predictions on two existing models

At N=16 the same 105 splits out of 6435 suffice for each model. We checked the other 6330 per model. The score norms are constant in both models, so g_i is constant. Thus (1) can also be evaluated on a single cell by replacing its last term with 2 Σ_{i<j in cell} R_ij/L². For unequal norms this expression is only guaranteed after averaging across the partition. We checked all 1820 four-cells and 120 pairs for both models, plus 105 whole pairings of an inhomogeneous eight-state control.

Maximize the sum of traces at specified times by splitting each subset into equal halves, optimizing each child separately, and adding the selected cell contributions weighted by cell size. Divide by N at the root. This finite dynamic program includes nonlinear adaptive questions. Subset columns indicate the times included in the sum.

    model      1       2       3      1+2     1+3     2+3     1+2+3
    V80        3       6       9       9       12      15       17
    V81       7/8    37/16   19/4    25/8    45/8   113/16    63/8

V80 recovers the three-way conflict. In V81 the first two separate optima sum to 51/16, while their joint maximum is 50/16. The same 1/16 temporal shortfall persists across all three deadlines. This is additional to the 1/16 fractional assembly gap at time two in V81. Equality of those two gap sizes is specific to the example.

Independent V81 graph check. With internal weights u at the half split and v at the quarter split, the first two traces are u/64 and 5/4+v/32. Across all halves, maximizing v by separately splitting each half gives max u=56, max v=34, max v at u=56 equal to 32, and max(u+2v)=120. One attaining sequence groups the first two and last two of these four cells, then uses the indicated pairs.

    (0,9) (4,11)    (6,13) (8,15)    (1,10) (5,12)    (2,7) (3,14)

Each pair has edge weight two and therefore achieves the time-three bound. The numerical predictions are internal consistency checks on previously constructed models, not estimates from noisy samples.

## E · A sharp boundary under nuisance refitting

On eight uniform states use a scalar target score s=(1,1,1,1,−1,−1,−1,−1) and nuisance h=(1,2,4,−7,−1,−2,−4,7). Both are centered and orthogonal, so full efficient information is one. On a balanced first report the reported centered space is one-dimensional. V75 shows efficient information is zero unless the nuisance sums to zero on a half. In that case the raw target trace remains. The four entries 1,2,4,−7 have distinct subset sums except for empty and full (binary expansion). Thus a zero nuisance sum selects matching indices on both sides, giving target sum zero, or selects one whole side. Efficient information is one on the sign split and zero on all 34 other splits.

Consider the eight halves choosing one state per opposite pair (i,i+4), with pair 3 fixed to its positive member. In the three remaining switches each edge indicator has degree at most two. The alternating sum over the cube of any affine combination of these indicators vanishes. The efficient objective has alternating sum one. No single graph with a fixed offset and scale represents it. This excludes value transfer, not all possible representations of the maximizing split.

The best uniform error of an unrestricted affine graph prediction is exactly 1/8 by the alternating sum lower bound. Raw trace minus 1/8 attains it since raw values off the sign split are 0 or 1/4. Requiring predictions to be nonnegative raises this to 1/5. The even side of the alternating sum has total at least 1−ε and the odd side at most 4ε. Scaling the raw trace by 4/5 attains the bound on all splits. Both predictors use the graph form by V81.

## Reproduction and handoff

Run python3 diagnostics/recovery82.py for design sizes and python3 diagnostics/check82.py for the held-out evaluations, strategy optima, direct graph checks and eight-state counterexample. Standard library only, exact rationals. A–E form one result with one registry entry. Review the inversion and distinction between cell and partition predictions first.

Questions for the next round, in priority order.

1. Can we predict when refitting requires genuine higher-order interactions, and how high the required order can grow with one nuisance direction?
2. Can one choose stable first questions when trace measurements have errors, with certified bounds on later strategy loss?
3. Which residual graphs admit a single nested sequence attaining all individual optima, and can we recognize them without enumerating trees?
