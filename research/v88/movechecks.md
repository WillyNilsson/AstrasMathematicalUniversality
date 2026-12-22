# V88 · Checks and handoff for normalization by translations

[Statement](move.md) · [Proof](moveproof.md) · [Arithmetic](moveprogram.md) · [Replay](lean/README.md)

## 1 · Lean boundary

The namespace is `V88.Move`. The main hypothesis of the dynamical results is (85). The pointwise convergence topology is expressed by membership in the closure of the range of individual translations.

| Module | Checked result |
|---|---|
| [MoveLine](lean/V88/MoveLine.lean) | Concatenation and uniform long averages from pointwise existence of short averages. |
| [MoveSample](lean/V88/MoveSample.lean) | Finite sums of commuting displacement lists, with repetitions, obtaining all uniform bounds simultaneously. |
| [MoveMany](lean/V88/MoveMany.lean) | One actual shift for a finite set of pairs and one map in the closure for all pairs. |
| [MoveKeep](lean/V88/MoveKeep.lean) | Preservation of arbitrary closed joint restrictions, fixed points, commutation and the retraction. |
| [MoveWire](lean/V88/MoveWire.lean) | The one-axis segment estimate and the implication of (85) from the pointwise lower limit. |
| [MovePenalty](lean/V88/MovePenalty.lean) | Finite penalty bound by compactness, including the empty test set. |
| [MoveRead](lean/V88/MoveRead.lean) | Both bound formulations of (84). |
| [MoveProgram](lean/V88/MoveProgram.lean) | Finite convex selection, normalization inside a given feasible orbit closure, and the equivalence with integer tests. |

The assignment of actual price spaces, continuity of their action, the use of normalization from the wire tests, the arithmetic product interpretation and any adelic completion are hand arguments. No measurability of the limiting map on the space of choices is used. It acts on a given probability measure as a point in a compact space of measures. We do not push arbitrary measures through that limiting map.

## 2 · Two limitations in the compact action model

Take $X=\mathbb Z\cup\{-\infty,+\infty\}$ with its order topology, integer translations and $f(x)=\mathbf1_{x=0}$. Every long average is at most the reciprocal of its length. Both limits of shifts towards the two ends are retractions fixing the ends and sending *every integer* to the corresponding end. They are distinct. Neither is continuous at the opposite end. Indeed no continuous translation-invariant retraction exists since its value on all integers would have to be constant. The closed singleton $\{0\}$ is not translation invariant and has no exact point.

On the two-point set exchanged by unit translation use the two complementary indicators. Each has minimum zero. Their sum is identically one. Separate minimization alone is insufficient, and (85) fails on the entire space. These examples concern the abstract hypotheses. No realization as an arithmetic price is asserted.

## 3 · Exact controls and review

[Diagnostics](../../diagnostics/move88.py), seed 880256, integer and rational arithmetic. Run `python3 -B diagnostics/move88.py` for 3,909 controls or append `--all-pairs` for 18,759. The latter covers 1,564 simultaneous directional estimates on 480 convolved lists, 173 checks of a common exact shift when the union bound forces one, 16,317 initial interval tests and 225 negative controls. The shifts act on markers through different linear forms. The check compares a finite average against an explicit penalty.

Review the selection and normalization separately. Check which relations remain closed and stable under one common group, particularly in using different rates. An important next problem is whether the entire collection of optimal **individual readings** at a fixed prime can also be retained. The result here keeps the common budget. The [stability criterion](stable.md) specifies the stronger property one would need for equality of all optimal readings.
