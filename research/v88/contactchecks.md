# V88 · Review status of the profile theorem

[Statement](contacts.md) · [Upper estimate](contactupper.md) · [Construction](contactlattice.md) · [Completion](contactfull.md)

The separate comparison build checks three parts in Lean.

* [ContactBalance](lean/V88/ContactBalance.lean) proves recurrence from logarithmic determinant, volume and fixed-line bounds.
* [ContactMass](lean/V88/ContactMass.lean) proves the finite error bound for passing from lower bounds to equalities at total two.
* [ContactTriangle](lean/V88/ContactTriangle.lean) proves the rational three-term bound equivalent to the pinned OpenAI definition.

The number-field geometry, reduction to three points, choice of new primes and diagonal argument are hand proofs for review. Review the content argument for nonprincipal ideals, the weight at complex places and the order of quantifiers in the last step. The checks below are separate from these hand proofs.

## Integer checks

Run `python3 -B diagnostics/contacts88.py` for 1,072 checks or add `--all-pairs` for 9,344. [Source](../../diagnostics/contacts88.py). All calculations are integral, including the scale cutoffs and the rounding for the two-dimensional closest-point approximation.

The experiment uses nine schedules of weights in quarters and scales $H=2^k$ for $k=20,24,\ldots,132$ or $1024$ in the long run. One real expansion at zero, primes assigned to zero, one or infinity, and lifted roots of $X^2-2Y^2$ at 7 and 17 test different patterns. The last schedule deliberately assigns two units to the same rational line. Both short and long runs check the lattice index, Gauss reduction, nesting and the determinant bound when consecutive shortest directions differ.

In the longer run the eight admissible schedules tested 2,016 lattices. A fixed sample selection rule kept the 1,919 with shortest scaled length at least $1/8$. The others were skipped, with no assertion about a waiting time. For each kept scale the test constructs two independent columns in exact congruence classes. It checks the archimedean cone and bounds the common content by the residual determinant. The 3,541 positive finite contacts have exactly the requested orders **after** removing the common content. The 252 overloaded cases have a fixed shortest direction and shortest scaled length $\sqrt{2}/H$.

This separates a useful subsequence from a guarantee at every scale. The latter is not claimed. Neither experiment tests an asymptotic abc estimate.
