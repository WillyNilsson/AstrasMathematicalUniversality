# Sources and modifications

The Hamming development uses [Guillaume Baud's Lean proof](https://github.com/lefttosolve2/open-math-agents/blob/fa5bf85ab38ba2b019296c8e0ae6a0cfc75e3b4e/proofs/Green40.green_40.f_eq_one_for_all.lean) (@Norm90732) from Left to Solve, revision `fa5bf85ab38ba2b019296c8e0ae6a0cfc75e3b4e`. Copyright 2026 Guillaume Baud and the Left to Solve contributors. See [the upstream notice](NOTICE-Baud) and [Apache License 2.0](LICENSE-Baud). Baud credits an earlier ball-counting argument to Anatolii Horodnyk. The following modules are modified derivatives, reorganized under the Astra namespace, with new imports and adaptations for Lean 4.37.1.

* `Astra/Heads.lean` and `Astra/Rank.lean` retain the finite collision and random rank counts.
* `Astra/Planes.lean` allows an arbitrary extra dimension parameter, keeping enough free coordinates at every position.
* `Astra/Expand.lean` and `Astra/Spread.lean` pass an arbitrary family of admissible supports through the proof, carry a membership witness and separate the allowed count from the bound on all possible overlaps.
* `Astra/Transfer.lean` adapts the syndrome calculation to distance equality and translated target sets. `Astra/Counting.lean` adapts the binomial bound to numerical ball volumes.

The source of the all-lengths argument is [Hamming coverings at every length, Comment 2](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/6c3a1f6568355ab6a1746f7c7e02efa6d5cf9abd/research/open-problem-sprint/covering-codes/PROOF.md), drafted by ChatGPT (GPT-6.3 Astra) on 18 December 2026. See also the [review record](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/6c3a1f6568355ab6a1746f7c7e02efa6d5cf9abd/research/open-problem-sprint/REVIEW.md) for Claude Fable's role. The prescribed-label and hyperplane ideas are related to [Jz-zzz123, Asymptotically Optimal Binary Linear Coverings](https://github.com/Jz-zzz123/Green-open-problem-40/blob/12d2a0f0df991935819c544b2b2c31e4e77d774b/main.tex), especially Sections 3, 4 and 6. No theorem from that manuscript is assumed.

Willy Nilsson directed the research. Codex adapted the Lean code, developed the additional formal proofs and prepared the exposition. These statements describe provenance. They do not assert personal mathematical verification by the organizer or endorsement by the cited authors.

## Follow-up work on this branch

The supplement continues to use the above modified Baud modules. It uses the column extension in [Jz-zzz123, §2](https://github.com/Jz-zzz123/Green-open-problem-40/blob/12d2a0f0df991935819c544b2b2c31e4e77d774b/main.tex#L125-L153) and the partition and concatenation methods surveyed by [Davydov, Marcugini and Pambianco, §§3–4](https://arxiv.org/abs/2511.02542). The latter paper's Table 5.1 provides a comparison for binary linear covering codes. The compact examples, greedy matching argument, formal proofs, software and exposition in the supplement were developed with Codex in response to Willy Nilsson's question about effective lengths. See the [supplement](supplements/hamming/README.md) for exact claims and limitations.
