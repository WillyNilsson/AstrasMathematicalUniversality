# V88 · Review handoff for recovery from one prime

[Statement](lossgrid.md) · [Grid proof](lossgridproof.md) · [Prescribed class](markers.md)

## 1 · What is formal

The [separate joint Lean track](lean/README.md) contains the following numerical results.

* [MarkerBox](lean/V88/MarkerBox.lean), [MarkerLine](lean/V88/MarkerLine.lean) and [MarkerGrid](lean/V88/MarkerGrid.lean) prove the counting argument, unique switch along a coordinate line and simultaneous choice of a minimizing row for every forward difference.
* [MarkerMass](lean/V88/MarkerMass.lean) proves the deficit identity and `V88.Marker.certificate` using only finite affine data with a common slope sum. [MarkerScale](lean/V88/MarkerScale.lean) proves the scalar recovery and log error estimate.
* [MarkerSelect](lean/V88/MarkerSelect.lean), [MarkerRead](lean/V88/MarkerRead.lean) and [MarkerCount](lean/V88/MarkerCount.lean) prove the separate claims about forcing one class, its constant increment, common optimizers and the cardinality of a necessary and sufficient family of representatives. They take the labeling, slope gap and existence hypotheses as inputs. See also [LiftPeak](lean/V88/LiftPeak.lean) for the maximizing-function argument.

The arithmetic and tensor arguments are by hand. They use (49), [the local matching calculation](tracegapblock.md), [coverage](tracegapcover.md) and [the expression loss identity](frequency.md). In particular (57) is a hand identification of the affine functions. There is no claim of an implemented oracle, finite arithmetic precision, efficient tensor construction, novelty or a counterexample to uniqueness of ordinary extension.

## 2 · Checks

Run `python3 -B diagnostics/lossgrid88.py --large` for 49,632 exact checks. All data are finite models.

* Eighty boxes exhaust 49,008 bases. There are 38,814 acceptances and 10,194 deficits. The code checks the error against **each** minimizing row and independently verifies injectivity of the directed-pair code on the failed tests.
* Seventy joint arrays with two or three inputs over the six-element permutation group use exact rational exponentials and arbitrary intercepts. The code queries the minimum, reconstructs the columns, then checks the existence of a single left translation on the whole array. It uses a fixed random seed and a failure threshold of 50 trials per case. The finite existence proof does not depend on these trials.
* For every pair of subgroups of that group, 408 pair tests and 65 representative checks test the prescribed classes. One exact tie demonstrates why blindly taking simultaneous increments can fail.

## 3 · Handoff

For the grid proof, strict improvement at the forward step and the half-open interval are important. For the arithmetic reconstruction, check that the products in (57) use separate traces and that only one common $\rho$ is used in (56). For the prescribed class result, the proof uses finiteness of **one** specially separating trace loss to get domination on all tensors. It does not show that an optimizer on an unrelated input has this finiteness property.

A next question is whether forcing that finite loss can change the best price on a separate input by an amount proportional to its power. A positive change would obstruct replacing arbitrary optimizers by restrictions. A zero change for every tensor would suffice for equality at first order by an approximation argument.
