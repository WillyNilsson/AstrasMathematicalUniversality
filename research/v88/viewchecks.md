# V88 · Review and reproduction of the three-view result

[Main theorem](threeviews.md) · [Inverse](viewinverse.md) · [Limits](viewlimit.md) · [Common input](viewfield.md)

## 1 · What is formalized?

Use the [separate comparison build](lean/README.md).

| Module | What to check |
|---|---|
| [SignedReading](lean/V88/SignedReading.lean) | Directed discrepancy bounds on finite subsets and across all tests assuming the isolation hypotheses |
| [MassView](lean/V88/MassView.lean) | Finite signed measures, grouping, and the joint lower bound from disjoint exceptional sets |
| [DiskView](lean/V88/DiskView.lean), [DiskPair](lean/V88/DiskPair.lean) | Actual complex quadratic maps including infinity, injectivity outside the disks, partner involution, fibers and the finite bound |
| [MassPool](lean/V88/MassPool.lean) | Disjoint sums on Mathlib's full $\ell^1$ space of real-valued functions over arbitrary index sets |
| [MassInverse](lean/V88/MassInverse.lean) | Fixed-point construction, exact recovery from the paired equations, perturbation bound, geometric convergence |
| [DiskFamily](lean/V88/DiskFamily.lean) | Construction of the actual operators, disjointness and recovery from (15) for any separated finite family of size at least three |
| [ThreePositions](lean/V88/ThreePositions.lean) | Exact position uniqueness over a field and the perturbation bound for the specific triple $0,3,6$ |
| [PathRead](lean/V88/PathRead.lean), [PathExist](lean/V88/PathExist.lean) | Signed test bounds on alternating lists, endpoint telescoping, disjoint lists under a group action with finite coincidence sets |
| [WorstTwo](lean/V88/WorstTwo.lean) | Weighted clipping arithmetic and the size of the set of honest readings common to two candidates |

The actual $\ell^1$ theorem uses the sums in (15) on exterior points as its source data. The construction of arithmetic data with that property is by hand. The degree-two function field fact, transfer from the group obstruction to all quadratic maps, field classification, weighted decoder and corrupted-list conclusions also retain hand steps. The test for a common arithmetic origin uses the conditional classification, not just reconstruction.

## 2 · Independent computations

Run `python3 -B diagnostics/views88.py` for 2,342 checks or add `--all-pairs` for 33,132. [Source](../../diagnostics/views88.py). These are rational calculations without floating-point tolerances.

* The larger run takes 3, 4, 5 and 7 centers. For each family all $3^8$ signed assignments on eight rational positions are included. Check the inverse identity by recovering exterior roots from the quadratic discriminant of the **output**, and independently computing the partner sum from the input. This gives 26,244 comparisons including the zero assignment.
* For every 73rd assignment check ten iterations including a signed perturbation at two outputs. There are 3,600 iterations and 1,710 tests of the mass law after restoring ramification. The rational experiment perturbs reachable rational coordinates only. The abstract perturbation theorem has no such restriction.
* There are 384 alternating paths up to length 96 pairs, starting at infinity. The first map cancels everything, the second leaves norm $1/n$ and every remaining map has norm one for input difference norm two. The 744 weighted comparisons include these paths. The remaining comparisons check fibers, joint positions, reciprocal ambiguities and the two conjugate roots in the field example.

## 3 · Handoff

Check that the factor $1/2$ occurs only once, when passing from raw pushforward to the corrected lists. Confirmation of (13) requires both the separated-map lower estimate and the all-map obstruction. The error model acts on the lists themselves. A finite-height approximation needs its own error analysis. In particular a bound for one scalar error per test does not give a summable error over infinitely many marks.
