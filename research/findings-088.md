# V88 · What can we measure without an extra copy?

Continuation of [V87](findings-087.md) from [its exact tip](https://github.com/WillyNilsson/AstrasMathematicalUniversality/commit/eb9aaa492c6357fb6b92090fd48bb9f7064f1e00). This is one research round with incremental checkpoints. The question is whether agreement between two arithmetic constructions extends beyond a convenient example. [Checks and handoff](v88/checks.md) · [Lean replay](v88/lean/README.md). No priority claim.

## A · What one triangle can hide

Imagine six cards, one for each ordered pair of different colors out of three. Keep a complete card at the origin. One observer sees the first color and the other sees the second. V87 priced this experiment with an **extra translated copy** arranged so that two reports meet and identify the whole card.

One can now make the two V87 formulas agree using a single placement with coefficient one. This works even if the measuring circle has flat sides. What is more surprising is that **one linear change of coordinates can match four chosen directions in any normed plane**. Five can expose the difference. [The proof and a test using only two cards at a time](v88/directions.md) separate a fact about triangles from a property of the tensor rules.

## B · The six cards with both observers in their original positions

For unit distances from the center and a right angle, V87 had a lower bound of $2.0784665967$ and an upper bound of $2.1972245773$, rounded here for comparison. Smaller is better for the upper bound. The units are natural logarithms.

Take a temporary copy of the complete card a distance of about $0.13207$ toward the middle of the two observers. The two colors can now travel part of the way together. Erase the temporary copy. This costs at most **2.191441929**, with a [Lean certificate](v88/lean/V88/Six.lean) for the original OpenAI price at the trivial absolute value. [The optimization](v88/relay.md) shows that the best value from this construction, even with arbitrarily many complete helpers, is $2.191441927389\ldots$.

The lower bound and the optimized upper bound play different roles. Neither proves equality for the original price. The next test is to send a partial linear description in place of a complete card.
