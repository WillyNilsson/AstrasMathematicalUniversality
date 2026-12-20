# Verification notes for certxiv:2612.00134v1

[Version of record](https://certxiv.org/abs/certxiv:2612.00134v1) · [PDF](https://certxiv.org/pdf/certxiv:2612.00134.pdf) · [Public replay job](https://certxiv.org/api/v1/jobs/job-635e62d30858) · [Proof snapshot](https://github.com/WillyNilsson/AstrasMathematicalUniversality/tree/1ef880bc19f2eaf11bf16ea9a3f9e82460e5bca9) · [Submission snapshot](https://github.com/WillyNilsson/AstrasMathematicalUniversality/tree/a71370d8ede5dd55711c5b81d284b4e0a88cf5b5)

These notes address the four points in the [automated review](https://certxiv.org/api/v1/papers/certxiv:2612.00134) of *Asymptotically optimal binary Hamming coverings at every length*. They accompany the public record. The original paper, claims, score and verification apply to v1 only. Later proofs on this branch have separate checks.

## 1. Source identity

The article cites `1ef880bc19f2`. The submitted repository includes the article and has revision `a71370d8ede5`. The Lean source tree at `Astra/` has Git object ID `d7c7b842b63dcfa2fbd125e92645d302552975ec` at **both** revisions. The diff of all Lean sources including the root import, Lake configuration and manifest, toolchain, axiom policy, registry and verifier was empty. The other changes consist of prose, article files, numerical tests and literature tooling.

Run from a clone containing both commits.

```sh
python3 supplements/hamming/v1/compare.py
```

The [script](v1/compare.py) also checks the SHA-256 of the repository PDF. The PDF downloaded from certXiv matched that file byte for byte, with SHA-256 `20e2b3c293e4bc2ecac55777b8adb915efefa221075e281fd4350a6d0660c988`. A separate [clean-source job](https://github.com/WillyNilsson/AstrasMathematicalUniversality/actions/runs/50669474187) at the proof revision accepted all six configured checkers. Its [independent report](v1/independent-check.json), [declaration and axiom audit](v1/theorems.json), [commit](v1/commit.txt) and [Lean build ID](v1/lean-version.txt) are verbatim extracts. Use `--archive path/to/the-downloaded.zip` to check their bytes against that job's original archive, while available. The archive digest was `56d55e04bbc73de471aedea736c5b4655cb4fd0beae3f2f4e32970ccc2bdf7d5`. Comparing files is a provenance check. Run the [verification commands](../../README.md#verification) at either pinned commit to repeat the formal checks.

## 2. A counting clarification on page 6

Read the sentence starting “If every chosen edge succeeded” as follows.

> In a good row with no failed edge, the credited pieces leave a fraction $1/q$ uncredited. The full hyperplanes leave at most this fraction uncovered.

Indeed, in the row plane the $q$ finite slopes cover every pair $(x,y)$ with $x\ne0$, and also $(0,0)$. The disjoint pieces used in the proof have $x\ne0$. Their complement has size $q$ in a plane of size $q^2$. The full union misses exactly the $q-1$ pairs $(0,y)$ with $y\ne0$. The counting argument only used the credited pieces. Other representations could cover still more. No term in the estimate or Lean statement changes.

## 3. Declaration coverage

certXiv reports TCB-0 and successful Lean kernel replay of the submission. Its claim-level index lists the seven author mappings as `paper_only`. The following crosswalk links each to the source actually replayed. Each fully qualified name, type and transitive axiom list occurs separately in the [project audit](v1/theorems.json). The common namespace is `Astra.Hamming`. The interpretation of the definitions and the correspondence with the prose are mathematical judgments.

| Paper claim | Lean declaration at the replay revision | Registry |
| --- | --- | --- |
| Finite estimate | [explicitBound](https://github.com/WillyNilsson/AstrasMathematicalUniversality/blob/a71370d8ede5dd55711c5b81d284b4e0a88cf5b5/Astra/Bound.lean#L98) | HAM-THRESHOLD |
| Growth of the cutoff | [thresholdGrowth](https://github.com/WillyNilsson/AstrasMathematicalUniversality/blob/a71370d8ede5dd55711c5b81d284b4e0a88cf5b5/Astra/Growth.lean#L86) | HAM-GROWTH |
| Exact limit, definitions expanded | [exactAllLengths](https://github.com/WillyNilsson/AstrasMathematicalUniversality/blob/a71370d8ede5dd55711c5b81d284b4e0a88cf5b5/Astra/Statements.lean#L27) | HAM-EXACT-FULL |
| Ball limit | [ballDensity_tendsto_one](https://github.com/WillyNilsson/AstrasMathematicalUniversality/blob/a71370d8ede5dd55711c5b81d284b4e0a88cf5b5/Astra/Limits.lean#L95) | HAM-KSV |
| Conjecture 1.1, definitions expanded | [ksv](https://github.com/WillyNilsson/AstrasMathematicalUniversality/blob/a71370d8ede5dd55711c5b81d284b4e0a88cf5b5/Astra/Statements.lean#L18) | HAM-KSV-FULL |
| Exact logarithmic estimate | [exactRate](https://github.com/WillyNilsson/AstrasMathematicalUniversality/blob/a71370d8ede5dd55711c5b81d284b4e0a88cf5b5/Astra/Rate.lean#L113) | HAM-RATE |
| Ball logarithmic estimate | [ballRate](https://github.com/WillyNilsson/AstrasMathematicalUniversality/blob/a71370d8ede5dd55711c5b81d284b4e0a88cf5b5/Astra/Rate.lean#L119) | HAM-BALL-RATE |

## 4. Pinpoint comparisons with the literature

* **The question.** [Krivelevich, Sudakov and Vu, p. 1812](https://www.cs.tau.ac.il/~krivelev/covcodes.pdf#page=1) define $\mu^*(R)$ by the limsup over all lengths of the least binary ball-covering density. Conjecture 1.1 reads “For any fixed $R$, $\mu^*(R)=1$.” The left column cites Chapter 12 of Cohen, Honkala, Litsyn and Lobstein. The year 2003 dates this formulation and does not establish who first asked it. Since every cover has density at least one, a limsup of one is equivalent to convergence here. The exact-sphere conclusion additionally requires a center at distance **equal** to $R$ even for input words that are centers. [Section III](https://www.cs.tau.ac.il/~krivelev/covcodes.pdf#page=3) uses a product on the exceptional words. The repair in v1 instead operates on syndromes before the final single shift.
* **Earlier bounds.** [Ellis, p. 2](https://arxiv.org/pdf/math/0409171#page=2) attributes $\mu^*(1)=1$ to Kabatyanskii and Panchenko via Theorem 12.4.11 of the book. Ellis studies normal codes as a further restriction. [Shapiro, Corollary 1.2, p. 1](https://arxiv.org/pdf/2605.19094#page=1) gives $\mu_q^*(R)\le e^{(1.8+\log\log R)/\log R}R\log R$ for $R\ge6$ and any alphabet size $q$. This includes the binary case. Its bound depends on $R$ and leaves the fixed-radius conjecture open.
* **Quantifiers.** [Green, Problem 40 and comments, pp. 20–21](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=20) asks about subspaces on an infinite sequence of lengths. The reference there to Struik [289] concerns unrestricted centers for radius two along a subsequence. That attribution is via Green. [Baud, lines 2014–2030](https://github.com/lefttosolve2/open-math-agents/blob/fa5bf85ab38ba2b019296c8e0ae6a0cfc75e3b4e/proofs/Green40.green_40.f_eq_one_for_all.lean#L2014-L2030) proves the linear liminf result. His `rank_average`, `span_U`, `balanced` and `rf_spread_heads` occur at lines 807, 1049, 1465 and 1501. The [source notice](../../NOTICE.md) records the adaptations. A linear liminf alone does not give the present all-length result.
* **Lifting.** [Jz-zzz123, §§3–4](https://github.com/Jz-zzz123/Green-open-problem-40/blob/12d2a0f0df991935819c544b2b2c31e4e77d774b/main.tex#L202-L352) develops disjoint representations and the simultaneous lift. [Theorem 6.1](https://github.com/Jz-zzz123/Green-open-problem-40/blob/12d2a0f0df991935819c544b2b2c31e4e77d774b/main.tex#L412) concerns prescribed labels. The [conclusion](https://github.com/Jz-zzz123/Green-open-problem-40/blob/12d2a0f0df991935819c544b2b2c31e4e77d774b/main.tex#L601) explicitly raises the unrestricted all-length problem. The [AIRR note](https://airr.science/papers/ARR-2026-3Y19VD63TP8SHBP5/), Lemma 3.1, pp. 3–4, uses a related projection for matched pairs in the sparse-ruler setting. Neither manuscript is a formal dependency. The later supplement also uses [the extension argument in §2](https://github.com/Jz-zzz123/Green-open-problem-40/blob/12d2a0f0df991935819c544b2b2c31e4e77d774b/main.tex#L125-L153).
* **The direct argument.** [Comment 2 of the original draft](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/6c3a1f6568355ab6a1746f7c7e02efa6d5cf9abd/research/open-problem-sprint/covering-codes/PROOF.md#L86) introduces the extra target positions, the reserve and the final shift. The formalized version allows only supports with exactly one target, uses $q$ finite slopes, separates the accuracy parameters and carries a multiplicative bound on the missed fraction through the repair. The external result used in Comment 1 is unnecessary.

The [search log and bibliography](../../research/hamming.md) describe coverage and limits. These comparisons do not establish priority, and automated evaluation is distinct from specialist peer review.
