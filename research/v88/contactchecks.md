# V88 · Review status of the profile theorem

[Statement](contacts.md) · [Upper estimate](contactupper.md) · [Construction](contactlattice.md) · [Completion](contactfull.md)

The separate comparison build checks three parts in Lean.

* [ContactBalance](lean/V88/ContactBalance.lean) proves recurrence from logarithmic determinant, volume and fixed-line bounds.
* [ContactMass](lean/V88/ContactMass.lean) proves the finite error bound for passing from lower bounds to equalities at total two.
* [ContactTriangle](lean/V88/ContactTriangle.lean) proves the rational three-term bound equivalent to the pinned OpenAI definition.

The number-field geometry, reduction to three points, choice of new primes and diagonal argument are hand proofs for review. Review the content argument for nonprincipal ideals, the weight at complex places and the order of quantifiers in the last step. Independent integer checks of the local construction are in preparation.
