# Astra's Mathematical Universality

Research infrastructure for formal mathematical proofs, reproducible computations, and literature review.

## Hamming covering supplement

[Follow-up results and code](supplements/hamming/README.md) · [Verification notes for v1](supplements/hamming/REVIEW.md) · [Published paper](https://certxiv.org/abs/certxiv:2612.00134v1)

The supplement proves a sharper all-length bound for every fixed radius at least two. At radius two, both excess densities are $O((\log\log n/\log n)^{1/9})$. The practical examples include a 14-bit exact-distance-two cover with 288 centers and a witness algorithm at 112 bits. The certXiv record applies to the [original proof and article](https://github.com/WillyNilsson/AstrasMathematicalUniversality/tree/a71370d8ede5dd55711c5b81d284b4e0a88cf5b5).

## Asymptotically optimal binary Hamming coverings at every length

[Read the paper](paper/hamming.pdf) · [Lean statements](Astra/Statements.lean) · [Proof guide and literature checks](research/hamming.md) · [Attribution](NOTICE.md)

For each fixed positive radius, both the minimum exact-sphere density and the minimum ball density tend to one as the binary word length tends to infinity through all integers. Centers are unrestricted. The expanded statements are `Astra.Hamming.exactAllLengths` and `Astra.Hamming.ksv`. The latter is the limsup conjecture in Krivelevich, Sudakov and Vu (2003). The full ball limit is in [Limits.lean](Astra/Limits.lean). [Rate.lean](Astra/Rate.lean) gives quantitative bounds for both problems.

The proof adapts Guillaume Baud’s Lean code and the direct argument of the AI research draft linked in the attribution notice. Lean checks the mathematical statements. Priority and interpretation require separate evaluation.

## Verification

The project pins Lean **4.37.1**, Mathlib **4.37.1**, and every transitive Lake dependency in `lake-manifest.json`. Python scripts use the standard library only (CI uses Python 3.12.8).

Install [Elan](https://lean-lang.org/install/) and Python 3.12. From the repository root:

```sh
lake exe cache get
python3 scripts/verify.py
lake check --paranoid
python3 scripts/numerics.py
python3 scripts/manuscript.py
```

This compiles every Lean module in `Astra/`, checks every visible project theorem and axiom for transitive assumptions, audits each registered verified theorem individually, runs the computational diagnostics, and generates research notes. On Linux, install `bubblewrap` before running `lake check --paranoid`; on macOS, use `lake env leanchecker Astra` for kernel replay and GitHub Actions for the sandboxed independent checks. `lake check --paranoid` independently replays the compiled proofs using the checkers bundled with the pinned Lean release.

The axiom policy permits `propext`, `Classical.choice`, and `Quot.sound` (ordinary Lean foundations). A verified result using `sorryAx`, `Lean.ofReduceBool` from `native_decide`, or another unapproved axiom fails verification. Partial proofs should be tracked in the registry without introducing admitted declarations into the compiled library. To test bounded mathematical statements with Lean, prefer verified tactics such as `decide` over `native_decide`.

## Research workflow

1. Register a conjecture in [`research/theorems.json`](research/theorems.json) with a unique ID, title, `kind: research`, `status: conjectured`, and a clear statement in `notes`.
2. Add the formal statement in a new Lean module under `Astra/` and develop its proof. Add imports to `Astra.lean` to expose public modules, and use `module` and `public theorem` for exported results. Track incomplete work as `partial`.
3. Set `status: verified` only after a proof exists. Specify both its `module` and fully qualified `declaration`. The audit verifies the declaration's type, module and transitive axiom dependencies. CI rejects invalid verified entries.
4. Add supporting experiments to [`diagnostics/checks.py`](diagnostics/checks.py). Fix seeds for randomized tests, record explicit tolerances and case counts, and use exact arithmetic where possible. Failed diagnostics must raise or return a failed status. These experiments provide computational evidence with a distinct status from formal proof.
5. Generate notes with `python3 scripts/manuscript.py`. Research results include Lean statements, source paths and axiom dependencies. Infrastructure demonstrations are listed separately. Output is written to `.research-build/research-notes.md`.

The registry separates the infrastructure smoke test from the Hamming results. The diagnostics include an exact-arithmetic test and exhaustive small checks of the transfer and repair lemmas.

## Automated research services

| Workflow | Trigger | Evidence |
| --- | --- | --- |
| Research verification | Push to `main`, pull request, manual | Compilation, axiom audit, kernel replay, numerical diagnostics, notes, provenance |
| Clean source rebuild | Monday, 04:37 UTC, manual | Fresh runner, no build or Mathlib cache, pinned dependency rebuild, independent multi-checker replay, and verification reports |
| Literature monitor | Monday, 07:23 UTC, manual, changes to search configuration | JSON and Markdown of candidate papers plus source coverage |

Find reports in [GitHub Actions](https://github.com/WillyNilsson/AstrasMathematicalUniversality/actions). Each successful verification artifact includes the commit, toolchain, lockfile, Python version, theorem audit, numerical results and generated notes. Literature reports are also uploaded when individual sources fail, preserving partial results and explicitly recording failures. Artifacts remain available for 90 days under GitHub's retention policy.

### Literature research

```sh
python3 scripts/literature.py
python3 scripts/literature.py --days 180
```

The monitor queries [arXiv](https://info.arxiv.org/help/api/), [OpenAlex](https://help.openalex.org/api/), and [Crossref](https://www.crossref.org/documentation/retrieve-metadata/rest-api/) for recent public bibliographic records. It deduplicates results by DOI, arXiv identifier and normalized title. Edit `research/literature.json` to add narrowly targeted queries for your conjectures. Current queries are broad starter searches based on the repository name. Search results are candidates for review and do not establish priority, correctness, or novelty.

An optional `OPENALEX_API_KEY` GitHub Actions secret increases the public API budget. An optional `LITERATURE_CONTACT` Actions variable supplies a contact email to API providers. The monitor works with anonymous access within public quotas.

### Reproducibility and dependency updates

Always commit `lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` together when upgrading Lean or Mathlib. Run `lake update` only for intentional dependency changes, review the resulting pins, and rerun verification and the source rebuild. A clean-source job builds only the required import closure from the pinned source dependencies and checks that lockfiles remain unchanged.

To reproduce a past result, check out its recorded commit, install the pinned toolchain and Python version, and run the commands above. Keep manuscript claims tied to theorem IDs and source commits so that any mathematical assertion can be traced to its verification evidence.

### Reviewing a research pull request

Open a draft PR with a stable claim ID in the research note and registry. GitHub runs the build, axiom checks, kernel replay and numerical diagnostics on the proposed merge. A newer revision cancels the previous run for that PR. Download the research-verification artifact and open review.md for claim status, exact audited statements, source mentions and computational coverage. The commit in the file identifies the tested checkout. The generated research-notes.md is a starting point for editing. A passing run can include open conjectures.

The literature-monitor artifact includes reading.md with up to 15 candidate works ranked by query overlap, source count and date. Review the coverage list for outages. Add public search terms in research/literature.json. A match across databases does not establish relevance or novelty. Both reports reuse existing results and run without an AI service.
