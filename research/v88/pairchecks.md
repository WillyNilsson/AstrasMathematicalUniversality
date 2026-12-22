# Arbitrary binary products · scope and handoff

[Statement](pairpower.md) · [Proof](pairproof.md) · [Pinned environment](lean/README.md)

## 1 · What is checked

The twelve modules below are in the separate Lean 4.36 track in `V88.Pairing`. All four matrices are variables in `binary_product`. The tensor `productW T` is defined by its four actual matrix blocks. The proof does not assume a special decomposition supplied by the user.

| Modules | Content |
|---|---|
| [PairNorm](lean/V88/PairNorm.lean), [PairEight](lean/V88/PairEight.lean) | Matrix size, isometry bound near the identity, elimination from the two equations. |
| [PairBlocks](lean/V88/PairBlocks.lean), [PairJoint](lean/V88/PairJoint.lean) | Block identities and conjugation by independent vertical matrices. |
| [PairPivot](lean/V88/PairPivot.lean), [PairBasis](lean/V88/PairBasis.lean), [PairAdapt](lean/V88/PairAdapt.lean) | Maximum minor, invertible scalar frames, simultaneous transport of both vertical slices. |
| [PairRows](lean/V88/PairRows.lean), [PairFactor](lean/V88/PairFactor.lean) | Bounded contraction, independent horizontal directions, arbitrary joint first matrix with inverse. |
| [PairRaw](lean/V88/PairRaw.lean), [PairProduct](lean/V88/PairProduct.lean), [PairPrime](lean/V88/PairPrime.lean) | Invertibility forced by crossing slices, the product with an arbitrary tail and arbitrary local maps, $|8|\le d^2$, $|2|<1$ and $|4|<d$ when $2\ne0$. Given $d<|2|\Rightarrow d\le|4|$, the conclusion is $|2|\le d$. |

The arithmetic specialization to ordinary prime powers, the identification of all positive powers with the product input, the matching permutations and the two-label construction are hand arguments. The threshold is asserted to be sharp over the rationals. A rounded upper bound is given at ramified places. No automated check of the literature or priority is claimed.

## 2 · Independent arithmetic checks

[Source](../../diagnostics/pairpower88.py), exact fractions and seed 880258. Run `python3 -B diagnostics/pairpower88.py` for 148 cases, or add `--all-pairs` for 1,263. The latter checks 288 maximal minors at the primes 2, 3 and 5, 192 pairs of conjugated block identities including the elimination coefficient, 774 nonzero words of the two-label construction and nine mixed powers with $1\le n\le3$. The mixed changes use rational shears with odd denominators and reverse frames on the other ends of the wires. They preserve the target and attain exact depth one. The unrestricted rational changes in the block and minor tests may have even denominators.

## 3 · Handoff

Check that the two partners use a **common** pair of vertical frames. The selection only requires an invertible horizontal map on the first site. The bound is insensitive to the transformation on the second site. Look next at shared labels. With one label every power is excluded modulo four. With two labels all powers pass. Which growth of label count buys a prescribed depth? Keep diagonal constructions distinct from general changes of basis and from the two-error preorder.
