import V87.Agreement
import V87.Realization
import V87.Recovery
import New.Model.Adelic.Main

open Function Finset Real NumberField IsDedekindDomain Discrete CatZeroCone ModP
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped NNReal RealInnerProductSpace Alphabet

open OAI.NumberTheory.Transcendence.Schanuel.CAT
open OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureCalibration

namespace V87.Rees

variable {L : Type} [Field L] [NumberField L] (X : FiltrationCone L)
  (P : HeightOneSpectrum (𝓞 L))

/-- No generic cone existence hypothesis is necessary. -/
theorem supply (K : Type) [Field K] [NumberField K] : Nonempty (FiltrationCone K) :=
  (AdelicModel.nonempty K).map FiltrationCone.mk

theorem zero_locus {x y : X} (hx : (filtration X).Cap x 0)
    (hy : (filtration X).Cap y 0) :
    observed P.pairing x y = dist x y ∧
    dist (point P x) (point P y) = dist x y := by
  have eq := observed_exact P hx hy
  rw [point_dist]
  exact ⟨eq, le_antisymm (reesDistance_le ..) (eq.symm.trans_le ((compatible_rees P).least ..))⟩

theorem zero_info {α : Type} (f : SampleSpace → α) :
    (filtration X).Cap (info X f) 0 :=
  fun _ => (FiltrationCone.lipschitzHeight_info _).le

theorem zero_smul {x : X} (h : (filtration X).Cap x 0) (t : ℝ≥0) :
    (filtration X).Cap (t • x) 0 := by
  intro a
  change FiltrationCone.lipschitzHeight a (t • x) ≤ 0
  rw [FiltrationCone.lipschitzHeight_smul]
  exact mul_nonpos_of_nonneg_of_nonpos t.coe_nonneg (h a)

theorem info_dist {α β : Type} (f : SampleSpace → α) (g : SampleSpace → β)
    (s t : ℝ≥0) :
    dist (ray P (info X f) s) (ray P (info X g) t) =
      dist (s • info X f) (t • info X g) :=
  (zero_locus X P (zero_smul X (zero_info X f) s) (zero_smul X (zero_info X g) t)).2

/-- An arithmetic pairing as a signed Busemann function, with an
inner product in the generic cone. -/
theorem info_charge {α β : Type} (f : SampleSpace → α) (g : SampleSpace → β) :
    -(ray P (info X g)).bus (point P (info X f)) = ⟪info X g, info X f⟫ := by
  rw [bus, pairing_info_eq]

set_option linter.concreteInstances false

variable [Digit] {Ω α β γ : Type} [Alphabet Ω] {E : SampleSpace → Ω}

/-- At *each fixed prime* the actual local readings implement the
temperature-calibration interface in a complete OpenAI CAT space. -/
theorem calibration (u : Uniform E) {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) :
    Reaches (X := Ω) t v (P := Target X P) (fun {_} f =>
      ray P (info X (f ∘ E)) (Real.toNNReal (t * Real.sqrt v))) := by
  apply Reaches.route ht
  intro A B f g h
  rw [info_dist, dist_smul_smul, mul_pow]
  have law := across X f g h
  rw [← infoComp_apply _ u, ← infoComp_apply _ u, CenteredFamily.dist_apply, law, Real.coe_toNNReal _ (by positivity), mul_pow, Real.sq_sqrt hv, mul_assoc]

theorem signed_comparison (A : Arena) (u : Uniform E) {f : Ω → α} {g : Ω → β} {w : Ω → γ}
    (fw : Refines f w) (gw : Refines g w) :
    8 * |Arena.entropy (A.read f 1) g -
      (ray P (info X (g ∘ E))).bus (point P (info X (f ∘ E)))| ≤
      shannon (f ⊔ᵣ g) - shannon w := by
  have cmp := V87.compare X P A u fw gw
  rw [pairing_info_eq, inner_comm, ← info_charge X P (f ∘ E) (g ∘ E), ← sub_eq_add_neg] at cmp
  exact cmp

/-- Simultaneous existence at all finite places in each number field,
including unbalanced observables. A full OpenAI Arena is not assumed. -/
theorem exists_calibration (K : Type) [Field K] [NumberField K] (u : Uniform E) :
    ∃ Z : FiltrationCone K, ∀ Q : HeightOneSpectrum (𝓞 K), ∀ t v : ℝ, 0 ≤ t → 0 ≤ v →
      Reaches (X := Ω) t v (P := Target Z Q) (fun {_} f =>
        ray Q (info Z (f ∘ E)) (Real.toNNReal (t * Real.sqrt v))) := by
  obtain ⟨Z⟩ := supply K
  exact ⟨Z, fun Q _ _ => calibration Z Q u⟩

end V87.Rees
