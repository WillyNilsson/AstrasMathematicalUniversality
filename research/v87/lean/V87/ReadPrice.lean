import V87.Diagonal

/-!
Quantitative transfer from a weighted tensor price in the OpenAI ERH files
to one experiment at any fixed local prime in an AAC filtration cone.
-/

open Function Finset Real Discrete ModP NumberField IsDedekindDomain
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped NNReal Classical

noncomputable section

namespace V87.Diagonal

variable (Ω : Type) [Fintype Ω] [Nonempty Ω]
  {S K ι : Type} [Field K] {w : Finset S → ℝ} {v : AbsoluteValue K ℝ}
  (p : Price w v) (s : Finset S) [Fintype ι] [Nonempty ι] (a : ι → K)

/-- The term removed by sampling is independent of every coefficient. -/
theorem finite {d : ℝ} (hd : 0 < d) (c : ι → ℝ) :
    ∃ z : Ω → ι,
      d * log (partition d c) - d * Sampling.budget Ω (Fintype.card ι) ≤
        free d c ((Law.uniform Ω).map z) := by
  obtain ⟨z, _, bound⟩ := Sampling.bounded Ω (B := fun _ : Unit => ι)
    (fun _ => id) (fun _ => d) c (tilted d c) (fun _ => hd.le)
    (fun _ => Fintype.card ι) (fun _ => card_le_univ _)
  rw [← (maximum hd c).1]
  refine ⟨z, ?_⟩
  simpa only [Sampling.value, Fintype.sum_unique, Law.H_id, free] using bound

/-- The arithmetic term uses the place v of the tensor. The information
is read at Q, which may be chosen independently. -/
def test {L : Type} [Field L] [NumberField L] (X : FiltrationCone L)
    (Q : HeightOneSpectrum (𝓞 L)) (E : SampleSpace → Ω)
    (b : ℝ) (r : ι → ℝ) (z : Ω → ι) : ℝ :=
  b * Q.pairing.pair (info X (z ∘ E)) (info X (z ∘ E)) +
    (Law.uniform Ω).avg (r ∘ z)

variable {Ω}

omit [Fintype ι] [Nonempty ι] in
theorem test_eq {L : Type} [Field L] [NumberField L] (X : FiltrationCone L)
    (Q : HeightOneSpectrum (𝓞 L)) {E : SampleSpace → Ω} (u : Uniform E)
    (b : ℝ) (r : ι → ℝ) (z : Ω → ι) :
    test Ω X Q E b r z = free b r ((Law.uniform Ω).map z) := by
  rw [test, pairing_info_eq, CatZeroCone.inner_self, norm_info_sq (u.dependsOnFinite.comp z),
    u.entropy_comp, ← Fibres.finite_entropy, free, Law.H, Law.avg_map]
  rfl

variable (Ω)

/-- The order of quantifiers is significant. The selected sample works
at every finite prime in every AAC filtration cone. -/
theorem transfer (hs : s.Nonempty) (hw : 0 < w s) (ha : ∀ i, a i ≠ 0) :
    ∃ z : Ω → ι, ∀ (L : Type) [Field L] [NumberField L] (X : FiltrationCone L)
      (Q : HeightOneSpectrum (𝓞 L)) (E : SampleSpace → Ω), Uniform E →
      let price := (p.cost (View.copies s (id : ι → ι)) a).unbotD 0
      let score := test Ω X Q E (w s) (fun i => log (v (a i)))
      (∀ y : Ω → ι, score y ≤ price) ∧
        price - score z ≤ w s * Sampling.budget Ω (Fintype.card ι) := by
  let r := fun i => log (v (a i))
  obtain ⟨z, bound⟩ := finite Ω hw r
  refine ⟨z, ?_⟩
  intro L _ _ X Q E u
  rw [formula p s a hs hw ha]
  change (∀ y : Ω → ι, test Ω X Q E (w s) r y ≤ w s * log (partition (w s) r)) ∧
    w s * log (partition (w s) r) - test Ω X Q E (w s) r z ≤ _
  simp only [test_eq X Q u]
  exact ⟨fun y => (maximum hw r).2 _, sub_le_comm.mp bound⟩

end V87.Diagonal
