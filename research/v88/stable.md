# V88 · When can one arithmetic price do the work of many?

[The exact matched comparison](matched.md) · [Proof and error bound](stableproof.md) · [Formal core and controls](stablechecks.md)

**Problem.** The tight AAC ground bound is optimized separately for each input. A complete adelic comparison uses a law on entire price functions, each of which prices a product by adding the two prices. Even if both sides start with one global geometry, these operations have different meanings. There are two separate questions.

* Does imposing the full geometric normalization at a place change **any** optimized value?
* Is there **one** normalized price that realizes all the optimized values simultaneously?

A single kind of order test distinguishes the questions. This is a hand theorem using the earlier local representation and rigidity results. Lean checks the abstract order criterion, separately from that arithmetic interpretation.

## 1 · Set-up

Fix one number field $K$, one nontrivial finite place $v$ over $p$, one common rate $\lambda>0$ and one homogeneous geometric log functional $H$ with the ERH rules. Write
$$
 F=p_{v,\lambda},\qquad \alpha=\lambda\log(p)/e_v.
$$
Here $F$ is the [power-regularized decomposition bound](minorants.md), the unpinned AAC value under [the ground identification](bidirectional.md). When the class of normalized whole-plane prices is nonempty, write $B$ for their pointwise maximum. All comparisons below take place **over $K$**, including the examples used to identify values. We use [the two-axis result](anchors.md) in moving between unpinned and pinned prices.

Use the following pairs, with an explicit recipe in [the proof](stableproof.md). The two tensors have the same ordinary geometric value. Their coordinate house masses, absolute sums, Euclidean Gram matrices and individual prices at every infinite place agree. At all finite places other than $v$ they are related by integral row maps in both directions. All these equalities persist after taking the product of both sides with the same tensor.

For the tight ground margins of this pair, using the single prime $v$, ask whether the first margin is **at least** the second. Reverse the convention if using losses. By cancellation this asks precisely whether $F(X)\ge F(Y)$. The known geometric term drops out. Any fixed finite list containing $v$ gives the same answer when using the corresponding local rules on both sides. A full sum can also be used if the margins converge. No positivity assumption is needed on the individual margins.

Call the test stable for a multiplier $Z$ if every yes stays yes on adjoining one more common copy of $Z$. The test includes pairs already carrying any nonnegative number of common copies. A wire is an equality tensor with a binary index at its two specified points. In the first row below use only the countable list
$$
 W_{n,1}\text{ joining }-ne_1,ne_1,\qquad
 W_{n,2}\text{ joining }-ne_2,ne_2,\qquad n=1,2,\ldots
$$
in the fixed Euclidean coordinates, with no change of rate.

## 2 · Two exact criteria

| Which common multipliers preserve every yes? | Equivalent assertion |
|---|---|
| The displayed binary wires | Whole-plane prices exist at $v$ and $F(T)=B(T)$ for every $T$. |
| All tensors | There is a **single** normalized whole-plane price $P$ with $P(T)=F(T)$ for every $T$. |

In the first row the maximizer may depend on $T$. In the second it is unique as a function on ground tensors. If using the continuous completion it is determined there by density. The second row is also equivalent to there being a law on normalized prices with $\mathbb E P(T)=F(T)$ on every input. Any such law must be concentrated on the maximizing function on ground inputs. This says nothing about other admissible laws that have smaller values somewhere, or different lifts to auxiliary coefficient rings.

**Why a single violation matters.** One verified yes-to-no reversal after one binary wire rules out pointwise agreement, or existence of a normalized price. A reversal after a general multiplier rules out a simultaneous maximizer. In the other direction any strictly positive discrepancy in the respective question forces a finite reversal. Repeating finite tests without finding one would not establish universal stability. No reversal in an actual AAC geometry is asserted here.

## 3 · What the criterion does for a given arithmetic geometry

Suppose the homogeneous ground functional satisfies the full AAC Liouville condition. At a fixed rate the unpinned bound $F_v$ then exists at every finite place and the family satisfies the arithmetic inequality with the appropriate absolute-sum height, by [the two-way comparison](bidirectional.md). If the second test passes at every place, the deterministic finite prices $F_v$ themselves give that bound and can be retained as point masses in the simultaneous comparison under [the stated extraction and selection inputs](synthesis.md). Conversely retaining **all** the sharp ground values in expectation at that rate forces the second test. This characterizes a stronger demand than retaining a given admissible law.

If the first test alone passes everywhere, individual normalized optimizers on each particular tensor suffice to reproduce the AAC pointwise bounds. This alone gives no common optimizer. At two sites [the matrix formula](padding.md) already forces the same reading; when a pinned price exists it prices every two-site tensor at $F(T)$. The stability test for the common witness genuinely involves larger configurations. We have no unconditional answer yet to either stability question for every homogeneous arithmetic geometry.

## 4 · An important distinction about the inputs

The test compares **two tight margins** with the same infinite data. It cannot be implemented from the truth value of `ObeysLiouville` alone. Knowing two margins are both nonnegative does not order them. It is the product structure of the underlying local prices, and the requirement that the same finite rules be used before and after the multiplication, that makes the test informative.
