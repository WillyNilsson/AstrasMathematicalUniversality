"""Small Mathlib API adaptations for the OpenAI 4.34.1 → AAC 4.36.0 comparison.

The runner checks each original file digest before any change, and the digest of
each port afterwards. No statement in either project's price or entropy code is
replaced by an assumption.
"""

import hashlib


def replace(data, edits):
    for line, rep, times in edits:
        if data.count(line) != times:
            raise RuntimeError(f"Unexpected replacement context: {line!r}")
        data = data.replace(line, rep)
    return data


def apply(path, raw):
    if path == "OAI/NumberTheory/Transcendence/Arith/Place/Defs.lean":
        # AddGroup.FG now agrees with AddMonoid.FG by definition.
        # AbsoluteValue.Completion now wraps UniformSpace.Completion.
        data = replace(
            raw.decode(),
            [
                ("AddMonoid.fg_of_addGroup_fg", "inferInstance", 2),
                (
                    "UniformSpace.Completion.norm_coe",
                    "by\n  change ‖algebraMap K v.abv.Completion x‖ = _\n  rw [AbsoluteValue.Completion.algebraMap_def]\n  exact AbsoluteValue.Completion.norm_coe",
                    1,
                ),
                (
                    "UniformSpace.Completion.denseRange_coe",
                    "(AbsoluteValue.Completion.denseRange_coe v.abv)",
                    1,
                ),
                (
                    "exact ⟨y.ofAbs, rfl⟩",
                    "refine ⟨y.ofAbs, ?_⟩\n  change e (algebraMap K v.abv.Completion y.ofAbs) = e _\n  rw [AbsoluteValue.Completion.algebraMap_def]\n  rfl",
                    1,
                ),
                (
                    ".continuous).comp v.completionEquiv.toRingHom",
                    ".continuous).comp\n    (AbsoluteValue.Completion.toCompletion.comp v.completionEquiv.toRingHom)",
                    1,
                ),
                (
                    "completion_extension.comp v.completionEquiv_isometry",
                    "completion_extension.comp\n    ((AbsoluteValue.Completion.isometry_toCompletion v.abv).comp v.completionEquiv_isometry)",
                    1,
                ),
                (
                    "  UniformSpace.Completion.extensionHom_coe (f.comp",
                    "  by\n  change (UniformSpace.Completion.extensionHom _ (v.isometry_comp_withAbs f hf).continuous)\n    ((algebraMap K v.abv.Completion x).toCompletion) = _\n  rw [AbsoluteValue.Completion.toCompletion_algebraMap]\n  exact UniformSpace.Completion.extensionHom_coe (f.comp",
                    1,
                ),
            ],
        )
        result = data.encode()
        if hashlib.sha256(result).hexdigest() != (
            "fce7bc326a81be922f6acf68ed7605a44bb51577ae9d68ae0a582e59f9b5a607"
        ):
            raise RuntimeError(f"Unexpected result of porting {path}")
        return result
    # Lean renamed the strong induction branch. The other two proofs
    # now give the type explicitly to the subtype continuity lemma.
    if path == "OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Tensor.lean":
        data = replace(raw.decode(), [("| h n ih =>", "| ind n ih =>", 1)])
        result = data.encode()
        if (
            hashlib.sha256(result).hexdigest()
            != "2956bc0c0ed1cbab2f971cf55f0b8bc633f59eb73a714260986c51de919a4a94"
        ):
            raise RuntimeError(f"Unexpected result of porting {path}")
        return result
    if path == "OAI/NumberTheory/Transcendence/Schanuel/TensorPrice/Basic.lean":
        data = replace(
            raw.decode(),
            [
                (
                    "IsInducing.subtypeVal.continuous_iff.mpr (continuous_pi h)",
                    "by\n    have H : Continuous (fun a : A => (f a : Obj K S → ℝ)) := continuous_pi h\n    exact H.subtype_mk (fun a => (f a).property)",
                    1,
                )
            ],
        )
        result = data.encode()
        if (
            hashlib.sha256(result).hexdigest()
            != "963beb4c7a81b7c05f4b08f7600713d1248e94e481b1c99cdb71607fb5b14e9b"
        ):
            raise RuntimeError(f"Unexpected result of porting {path}")
        return result
    if path == "OAI/NumberTheory/ExtendedRiemannHypothesis/TensorRate/Compactness.lean":
        data = replace(
            raw.decode(),
            [
                (
                    "IsInducing.subtypeVal.continuous_iff.mpr (continuous_pi h)",
                    "by\n    have H : Continuous (fun a : A => (f a : Obj K S → ℝ)) := continuous_pi h\n    exact H.subtype_mk (fun a => (f a).property)",
                    1,
                )
            ],
        )
        result = data.encode()
        if (
            hashlib.sha256(result).hexdigest()
            != "85cab37b4fce2117428ccee575c8c4d9d645da407307e18f64445e78c81746bb"
        ):
            raise RuntimeError(f"Unexpected result of porting {path}")
        return result
    return raw
