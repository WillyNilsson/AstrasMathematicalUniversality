# V88 · Review handoff for the two-array test

[Statement](tracegap.md) · [Local proof](tracegapblock.md) · [Arithmetic proof](tracegapcover.md)

## 1 · What is formal

In the [separate joint Lean track](lean/README.md) the following theorems use abstract numerical inputs.

* [TraceAlign](lean/V88/TraceAlign.lean) gives one matching from integer product comparisons and an exponential mass bound, allowing nonconstant positive scales.
* [TraceTilt](lean/V88/TraceTilt.lean), [TraceChange](lean/V88/TraceChange.lean) and [TraceRead](lean/V88/TraceRead.lean) prove the two tangent bounds, convergence without rate, and the sum over columns. In `V88.TraceLoss.readout` divide log prices by $rW$, take shift $\ell m_t/W$ and multiply the conclusion by $W$.
* [TracePair](lean/V88/TracePair.lean) and [TraceTail](lean/V88/TraceTail.lean) prove the pair bounds and eventual affine formula given attained minima and finitely many slopes. [TraceIndicator](lean/V88/TraceIndicator.lean) gives the finite separation estimate.

The tensor application, integral projections, Galois action, one-place height argument and uniqueness test are hand mathematics. Dependencies include [the extension argument](localorbit.md), [the ordinary trace method](fieldorderproof.md), [first-order optimization](frequency.md) and the standard arithmetic facts about the localized integer lattice, CRT and Minkowski. This proof from (49) does not assume the law-lifting theorem or an archimedean completion theorem.

## 2 · Two safeguards

Testing only powers of each coordinate can lose the matching. In exponential coordinates, $(2,2)$ and $(1,3)$ have equal totals. The pure power sums of the former are at most the latter for every positive integer power by convexity. The mixed products have the opposite strict inequality $4>3$. The mixed product step in (53) is essential to that argument.

A global integral basis of the extension is unnecessary. A basis spanning a proper sublattice at $v$ need not work. For example in $\mathbb Q(i)$ take $(1,5i)$ at $5$. The element $i$ is a unit at both places, but multiplication sends $1$ to $(5i)/5$. The matrix need not be integral. This is a failure of a proof step under a weakened hypothesis.

## 3 · Checks

Run `python3 -B diagnostics/tracegap88.py --large`. All 7,784 comparisons use exact arithmetic.

* For the group of six permutations of three letters, vary both subgroups over all six choices. Test 2,736 transport identities and 2,280 paired optimizations, of which 773 show a strict discrepancy. The weights and intercepts here are artificial. They are controls for the finite formulas, with no realization by a noninvariant geometric tensor price claimed.
* For $p=5,13,17,29$ take $L=\mathbb Q(i,\sqrt p)$ and $v=p$ over $\mathbb Q$. There are two places above $p$, both ramified. The basis $1,i,\sqrt p,i\sqrt p$ is full locally since $i$ splits with distinct roots and $X^2-p$ is Eisenstein at each factor. Lift the two idempotents modulo $p^n$ up to $n=31$. Test 496 projector products and 1,984 vanishing cross terms. For $p=a^2+b^2$ the complementary elements $a\pm bi$ give 248 checks on actual two-site trace matrices. In units of $\log p$ the loss of a full-rank four-by-four matrix is the determinant valuation divided by four, by integral diagonalization and the scalar direct-sum rule. The increment is $n/2$ for either element to power $n$. This example has uniform ordinary weights.
* Forty checks exercise the pure power control of §2. The proof for all powers is the convexity argument there.

## 4 · Next review

Check the orientation $\tau^{-1}z$ in (55) and the order of the two limits. A separating product is fixed before the scalar is made deep. One can next ask whether the full vector of conjugate costs can be recovered **using only the optimizations**, without a chosen local sample. Even perfect recovery would leave open whether distinct extensions exist for the geometries of interest.
