# V88 · Can two arguments use exactly the same choices?

[How to construct the arrays](cycleproof.md) · [Why the means suffice](cyclelaw.md) · [Varying rates and geometries](cyclebase.md) · [Three small matrices](cycleexamples.md) · [Formal scope](cyclechecks.md)

**Hand theorem for review.** For two compact families, under the convexity hypotheses below, exactly one of the following holds.

* They have a common choice on the data being compared.
* There are two actual integral arrays. Every choice in the first family strictly prefers the second array, and every choice in the second family strictly prefers the first.

Here a choice prefers an array if it gives the array the **larger arithmetic margin**. Both arrays are evaluated with the same choice. The separating pair can have full column rank at one point. When matching the finite data alone, the arrays can have identical contributions at infinity, even sample by sample. This gives a finite obstruction to the existence of a common choice, without claiming an algorithm for testing unanimity in a given family.

## 1 · What is being compared?

Use one number field $K$, ground-field inputs, all placements and the weights $n_v$ as in [the earlier comparison](synthesis.md). Each choice has a positive rate $\lambda$ and a tuple $\mu=(\mu_v)$ of Radon probabilities on individual local log prices. A **local law** includes the joint values on all tensors and placements at that place. There is no specified joint sampling law across different places.

The following versions use the same proof.

| Data to share | Hypotheses on each family | Permitted comparison |
|---|---|---|
| A tuple of finite laws at a fixed common $H,\lambda$ | Nonempty, compact and convex in the tuple of laws. [Unpinned additive minorants](minorants.md) are allowed. No arithmetic validity needed. | The finite difference (65) on matched full-rank arrays. For normalized laws this also compares either budget margin or a completed margin. |
| A full tuple including the infinite laws at fixed common $H,\lambda$ | As above, with the local archimedean rules of [ADL](reconstruction.md) and normalized finite rules. | Compare whole margins on integral full-column-rank arrays using the same choice on both. |
| $H,\lambda$ as well as the tuple, with these parameters allowed to vary | Compact, positive rates, convex in laws **at each fixed pair** $H,\lambda$. Require the local scaling bound (70) at every observed place. The stated product estimates imply it. | As in the preceding rows according to which places are compared. |

One may project a family onto all finite places before testing. In the first row one can also restrict to a specified nonempty set of finite places. For that restriction the arrays must be integrally row-equivalent at every omitted finite place, and the proof chooses its scalar corrections at an observed place. For full comparisons with variable parameters the conclusion is equality including $H,\lambda$. Under the usual continuity rules, equality on the ground field identifies the marginal laws on the completions.

All compactness is for the global coordinates, rate and weak laws on the corresponding common compact spaces of ground evaluations. These are the hypotheses used in [the compactness discussion](expose.md). In the unpinned setting we only use compactness, the product and scalar rules, the upper bounds, integral maps and projection. Mixtures use the same coefficients for the entire tuple. A common deterministic choice in an arbitrary nonconvex set of tuples is a different question. See [the examples](cycleexamples.md).

## 2 · Relative scores and cycles

All arrays in a test have the same column format, at the same sites. At one distinguished site they have full column rank. Row counts can be padded to agree. For finite data use
$$
   \Delta_C(X,Y)=
   \sum_{v\ {\rm finite}} n_v\int (P(X)-P(Y))\,d\mu_{C,v}.
\tag{65}
$$
This is a finite sum. Outside finitely many places every array is integrally row-equivalent to the same identity record. Even for unpinned laws use (65) **directly**. Two separate infinite sums of deficits could diverge. For normalized laws on arrays with the [matched presentation](tight.md), (65) is the difference of the respective margins, since the finite terms carry a plus sign in the margin and the geometric and infinite terms cancel. With full data add the analogous terms at infinity, permitting arbitrary full-rank presentations. The result is the full margin difference by the common geometry of a full column frame.

Let $\mathcal C_1,\ldots,\mathcal C_m$ be the families, $m\ge2$, in any prescribed cyclic order. The alternative to a common member is the following **strict cycle**, with $X_{m+1}=X_1$.
$$
  \boxed{\quad
   \exists X_1,\ldots,X_m,\qquad
   \forall i,\ \forall C\in\mathcal C_i,\quad
      \Delta_C(X_i,X_{i+1})<0 .\quad}
\tag{66}
$$
Each family has its own edge. One common member would give a sum of strictly negative differences telescoping to zero. The force of the result is that emptiness always gives such a cycle under the stated assumptions.

## 3 · Why the order of the operations matters

[Comparing two separately optimized margins](ordercut.md) can access all nonnegative linear tests on the normalized finite means. The present question asks whether **some single choice** gives $X$ at least the score of $Y$. That is the sign of a maximum of a **difference**. Reversing the inputs now makes signed tests possible. For two families both denying opposite comparisons on the same pair is the certificate (66).

A useful special case takes one family to be a singleton. The other contains this exact choice if and only if every ordering it gives on the prescribed pairs is satisfied by some member of the other family. That member may initially depend on the pair. Consequently these answers determine an entire compact family under the hypotheses, including members that do not maximize any single positive objective. In the fixed-parameter case without convexity the same proof tests intersection of the closed convex hulls of the tuples.

## 4 · Significance for the source comparison

For example, one can take the finite laws satisfying an AAC absolute-sum estimate at a prescribed geometry, with additional closed convex requirements, and compare them to the projection of an independently constrained family of ADL comparisons. A common tuple has **all** the finite marginal distributions in common. If the second family supplies the full wire values, equality of laws forces these values on the first as well. If the same infinite laws are also required, use the whole-margin version for two full families. This tests exact equality in a way that equality of best scores need not.

[The earlier completion argument](numberlaws.md) gives a positive result under its hypotheses for a prescribed normalized family. Criterion (66) also applies to further restrictions for which that argument does not select a common witness. It neither asserts the existence of a disagreement between the two sources nor identifies a witness from the public proofs. The input families, including which choices are permitted, must be specified. The proof uses elementary separation and standard approximation results together with the arithmetic row operations. No priority claim is intended.
