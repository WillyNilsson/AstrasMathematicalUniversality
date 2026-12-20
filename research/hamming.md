# Hamming coverings at every length

[Article](../paper/hamming.pdf) · [LaTeX](../paper/hamming.tex) · [BibTeX](../paper/references.bib) · [Sources and code credits](../NOTICE.md)

## Reading the statements

Fix a positive integer radius. The length runs through **all sufficiently large natural numbers** and centers are arbitrary finite subsets of the binary cube.

* [Statements.lean](../Astra/Statements.lean) gives both problems with their definitions expanded. HAM-EXACT-FULL and HAM-KSV-FULL should be compared directly to the intended statements. The minimum uses a natural-number infimum. For lengths below the radius there is no exact cover, so the exact density outside its intended range has Lean's default value zero. No asymptotic conclusion uses these lengths.
* [Limits.lean](../Astra/Limits.lean) proves both full limits, HAM-EXACT and HAM-KSV, and a formulation with an arbitrary positive error. The proof of the limit first fixes the accuracy, then takes all lengths above the resulting threshold.
* [Rate.lean](../Astra/Rate.lean) proves the stronger logarithmic error estimates with denominator `(3*r+8)*(r+1)`, as well as the rate from the initial research note. [Bound.lean](../Astra/Bound.lean) and [Growth.lean](../Astra/Growth.lean) give the explicit finite statement and threshold bound. Neither the enormous cutoffs nor the existence argument give an efficient search algorithm.
* [Tagged.lean](../Astra/Tagged.lean) enforces one target and exactly r distinct columns. [Primary.lean](../Astra/Primary.lean) proves the almost-cover at a prescribed length using [Parameters.lean](../Astra/Parameters.lean). [Repair.lean](../Astra/Repair.lean) handles all exceptions. [Transfer.lean](../Astra/Transfer.lean) uses one shift, without a surjectivity assumption. [Counting.lean](../Astra/Counting.lean) proves the lower bounds.

The article cites proof revision [1ef880bc19f2](https://github.com/WillyNilsson/AstrasMathematicalUniversality/tree/1ef880bc19f2eaf11bf16ea9a3f9e82460e5bca9). To compare the proof files with the submitted revision, run the following in a checkout with both commits. See the [supplement](../supplements/hamming/REVIEW.md) for the recorded comparison.

```sh
git diff --exit-code 1ef880bc19f2eaf11bf16ea9a3f9e82460e5bca9 a71370d8ede5dd55711c5b81d284b4e0a88cf5b5 -- Astra Astra.lean lean-toolchain lakefile.toml lake-manifest.json research/axiom-policy.json research/theorems.json
```

See the [build instructions](../README.md#verification) for the kernel replay and audit. The [verification workflow for the proof snapshot](https://github.com/WillyNilsson/AstrasMathematicalUniversality/actions/runs/50669471307) records an independent checkout and build. The generated registry gives Lean's actual types and axiom lists. Its output is never substituted for a proof. To rebuild the article from the self-contained source, run `pdflatex hamming.tex` twice from `paper/`. The embedded bibliography also has a standalone BibTeX counterpart for indexing.

## What was checked in the literature

Search date 20 December 2026. A title search alone cannot certify originality. No claim of priority is attached to these results.

| Source | Relevance and limits |
| --- | --- |
| [Krivelevich, Sudakov and Vu](https://www.cs.tau.ac.il/~krivelev/covcodes.pdf), Conjecture 1.1 and §III | The binary limsup conjecture, the citation to Chapter 12 of Cohen et al., and the use of products to handle a remainder. The conjecture is older than its appearance in this paper. |
| [Ellis](https://arxiv.org/abs/math/0409171), introduction | Historical attribution of the unrestricted radius-one case to Kabatyanskii and Panchenko. Ellis's normal codes have an additional restriction. The published Ellis article has a longer title than the preprint. |
| [Green](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf), pp. 20–21 | Linear versus unrestricted centers and subsequences versus all lengths. The radius-two unrestricted subsequence attribution to [Struik](https://doi.org/10.6100/IR425174) is via Green. The thesis metadata were checked separately. |
| [Shapiro](https://arxiv.org/abs/2605.19094), Corollary 1.2 | Improves the general upper estimate for radii at least six. It remains an upper estimate depending on the radius. |
| [Baud](https://github.com/lefttosolve2/open-math-agents/blob/fa5bf85ab38ba2b019296c8e0ae6a0cfc75e3b4e/proofs/Green40.green_40.f_eq_one_for_all.lean) | The formal linear liminf theorem. The present proof adapts the finite counting and projection arguments. |
| [Jz-zzz123](https://github.com/Jz-zzz123/Green-open-problem-40/blob/12d2a0f0df991935819c544b2b2c31e4e77d774b/main.tex), §§3–4, 6, 8 | Hyperplanes, prescribed summand labels and the remaining all-length question. The direct proof does not invoke Theorem 6.1 as a hypothesis. |
| [Anonymous AIRR note](https://airr.science/papers/ARR-2026-3Y19VD63TP8SHBP5/), Lemma 3.1 | Related private-coordinate projection for matched pairs in the restricted sparse-ruler problem. This source is a working paper. |
| [Direct draft](https://github.com/WillyNilsson/OpenAIAnthropicMathExtensions/blob/6c3a1f6568355ab6a1746f7c7e02efa6d5cf9abd/research/open-problem-sprint/covering-codes/PROOF.md), Comment 2 | AI-generated source of the target and reserve construction. The formalized version varies the accuracy parameters separately and uses finite slopes. |

The initial three-query [Astra search](hamming-literature.json) started at 2024-12-20 and returned 153 merged candidate metadata records across arXiv, Crossref and OpenAlex. Run `python3 scripts/literature.py --config research/hamming-literature.json` for a rolling update. Metadata hits include irrelevant works. The search also examined OpenAlex's 32 indexed citations of [W2107482120](https://openalex.org/W2107482120), supplementary arXiv searches, DataCite and public repository records. Direct Zenodo search was unavailable. Neither new uploads nor unpublished work can be ruled out. For instance, [Himelfarb and Schwartz](https://arxiv.org/abs/2608.12595) use “nearly-perfect” for equality in a finite-length bound, a different question from convergence of the density.

The certXiv citation preflight parsed eleven records, with six matches, five unresolved titles, and zero missing or mismatched identifiers. The unresolved works are Green's problem list, the Lean source, the prescribed-label manuscript, the AIRR working paper and the AI draft. All five are linked directly. This metadata check does not evaluate proofs or assign a journal verification tier.

## Independent finite tests

Run `python3 diagnostics/hamming.py` to check 7,296 inputs using only integer arithmetic. This enumerates every list of one to three columns in a two-bit primary group, every target subset, every feasible positive radius and two choices of reserve dimension. It constructs the actual binary words and checks every shift, the exact-distance neighborhoods, the average size and the reserve price. Repeated and zero columns, a trivial reserve, padding, empty target sets, overlapping targets and exceptions, and nonsurjective check maps all occur. These finite tests are separate from the formal proof.
