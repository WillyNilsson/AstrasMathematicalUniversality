# V74 · What changes when a parity observer gains one nonlinear feature?

CHANGE-074. Research draft for review. Continues the V73 witness on the same branch. No novelty or Lean claim.

## A general limit on fixed measurements

Let A have 2^s points, s positive. Suppose no original affine parity on A is balanced. Permit binary questions from the linear span over F₂ of those affine functions and t arbitrary extra binary functions. If s fixed questions identify A, their vectors of answers run through every s-bit word exactly once. Every nonzero combination of the questions must therefore be balanced. Their span maps injectively to the quotient by the original affine functions restricted to A. This forces t ≥ s. With unrestricted choice of features this is tight by assigning an arbitrary s-bit label to each point. That upper bound assumes access to the labels and makes no computational efficiency claim.

## Search on V73

Take its 64 points A in seven bits. The V73 histogram excludes every balanced parity, hence seven original queries are necessary even with feedback. Any invertible affine reparameterization preserves the query family. Search the entire specified family of reversible changes

    y_k = x_k XOR (x_i AND x_j),    y_l = x_l for l ≠ k,

with distinct indices, i<j, numbered from zero at the low bit. Each is its own inverse. A parity in y is an original parity plus at most the single feature x_i x_j. Thus six fixed questions are impossible by the quotient argument, even allowing both old and new queries. Reading seven coordinates suffices.

For adaptive observation the search succeeds for **all 105 changes**. On a non-singleton set try every nonzero mask in increasing order, recursively requiring exact halves on both sides. A full six-question tree on 64 points requires these halves. Replay checks that all 64 distinct six-bit words occur. For the first gate (1,2,0), the first mask is 9, so the first question in original coordinates is

    x_0 XOR x_3 XOR (x_1 AND x_2).

A second search keeps this root and uses only original parities afterwards. This succeeds for each of the 105 chosen roots, one per gate with possible repetitions. Consequently one nonlinear question is necessary and sufficient in the mixed adaptive model. Fixed strategies need six independent added features modulo affine functions to achieve the same depth. These are different resource measures.

## Transfer and limitation

On V73's conditional 2048-point set use the same change on the first seven coordinates. By the product identity, transformed adaptive depth is 6+5=11. Fixed depth remains 12. Indeed for any list of 11 linear forms in the transformed coordinates to separate the product, the five free columns must have rank five. Quotient their image out of the answer space. The remaining six linear measurements would have to separate the transformed 64 points since each base point generates an entire coset. This contradicts the fixed bound. Reading all 12 varying coordinates suffices.

This result changes the permitted physical observations. Computing a new feature from a hidden input is not free in V71's entry oracle. If the original questions are transported with the relabeling, every decision tree transports as well and the cost is unchanged. The V71 global gap is still open. The algorithm searched masks within a human-specified family and did not invent the transformation language.

## Checks and handoff

Run python3 diagnostics/recovery74.py and python3 diagnostics/check74.py. The independent replay also counts ordered pairs with each nonzero difference. Minimum counts 18, 20, 22, 24 occur for 3, 31, 39, 32 gates respectively. Every nonzero direction occurs, giving a second fixed-query obstruction by the kernel of any six-row matrix.

Next compare equally good recovery trees as statistical observers. Does the most useful first question change when an unknown nuisance parameter may be refitted as in V67?
