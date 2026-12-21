# Replaying V88

This is a separate comparison build, using the [V87 environment and source pins](../../v87/lean/README.md). It leaves the Astra project, its toolchain and its verification workflow intact. Use a clean checkout of `lsernau/abc-lean` at `6b1a33c1a32933e35fb9584b09ac00f74f4eea16` as in those instructions. Run from this repository's root.

```sh
python3 -B research/v88/lean/replay.py ../abc-lean-v87
```

Optionally supply `--openai ../math` with the V87 pinned OpenAI files available under `../math/lean/`. The runner imports the V87 manifest and compatibility edits, checks the same hashes, builds and replays its modules and audit, then builds and replays the V88 modules with a new declaration audit. It checks the source lists against the module lists. `--output PATH` keeps the fresh build in a directory that must not exist beforehand. `--roots` also repeats the V87 upstream proof dependency check.

| Module | What to check |
|---|---|
| [One](V88/One.lean) | The endpoint argument includes zero side lengths. The single-placement theorem quantifies over alphabets and reports after choosing the sites. It retains the translated copy. |
| [Relay](V88/Relay.lean) | The two ordinary upper bounds are proved separately on the actual layouts. In the OpenAI convention the centered price automatically includes the label at zero. AAC includes it explicitly. |
| [Six](V88/Six.lean) | The original six pairs, the rational witness and a strict bound for arbitrary orthonormal positions. |

[Audit88.lean](Audit88.lean) rejects new axioms or theorem dependencies beyond `propext`, `Classical.choice` and `Quot.sound` in the V88 modules. The main repository audit never implies verification of the hand arguments or this separate joint build. Read the Lean statement for each precise scope.
