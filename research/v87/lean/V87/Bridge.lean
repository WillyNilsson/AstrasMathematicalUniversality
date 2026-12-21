import V87.LocalCost
import V87.Price
import V87.Shear

open Function Finset Real NumberField IsDedekindDomain Discrete CatZeroCone ModP
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped NNReal RealInnerProductSpace Alphabet

namespace V87

variable {L : Type} [Field L] [NumberField L] (X : FiltrationCone L)
  (P : HeightOneSpectrum (𝓞 L)) {Ω α β γ : Type} {E : SampleSpace → Ω}

/-- Use the actual pair from the arithmetic product formula. -/
noncomputable def localCost (E : SampleSpace → Ω) (f : Ω → α) (g : Ω → β) :=
  entropy (g ∘ E) - P.pairing.pair (info X (f ∘ E)) (info X (g ∘ E))

set_option linter.concreteInstances false

variable [Digit] (A : Arena) [Alphabet Ω] {f : Ω → α} {g : Ω → β} {w : Ω → γ}

/-- Both costs lie in the same interval on the same pair of readings.
This uses arbitrary finite-output maps and any common deterministic w. -/
theorem both (u : Uniform E) (fw : Refines f w) (gw : Refines g w) :
    let h := shannon (f ⊔ᵣ g) - shannon f
    let T := shannon (f ⊔ᵣ g) - shannon w
    let M := shannon f + shannon g - shannon (f ⊔ᵣ g) - shannon w
    Bounds h (shannon g) T M (Wire.cost A f g) ∧
    Bounds h (shannon g) T M (localCost X P E f g) := by
  intro h T M
  refine ⟨Wire.bounds A fw gw, ?_⟩
  let := Fintype.ofFinite Ω
  have cmp := prime_bounds X P (u.dependsOnFinite.comp f) (u.dependsOnFinite.comp g)
    (W := w ∘ E) (fun _ _ eq => fw eq) (fun _ _ eq => gw eq)
  rw [show pair (f ∘ E) (g ∘ E) = (f ⊔ᵣ g) ∘ E from rfl, u.entropy_comp, u.entropy_comp,
    u.entropy_comp, u.entropy_comp] at cmp
  unfold h T M localCost
  simp only [u.entropy_comp, shannon_eq_entropy]
  exact cmp

/-- Direct comparison for every Arena, arithmetic filtration cone,
fixed prime and common observation. No joint positivity is required. -/
theorem compare (u : Uniform E) (fw : Refines f w) (gw : Refines g w) :
    8 * |Arena.entropy (A.read f 1) g +
      P.pairing.pair (info X (f ∘ E)) (info X (g ∘ E))| ≤ shannon (f ⊔ᵣ g) - shannon w := by
  obtain ⟨a, b⟩ := both X P A u fw gw
  have d := a.compare b (sub_nonneg.mpr (shannon_mono (.fst : Refines (f ⊔ᵣ g) f)))
    (sub_le_sub_left (shannon_mono fw) _)
  have eq : entropy (g ∘ E) = shannon g := by
    let := Fintype.ofFinite Ω
    rw [u.entropy_comp, shannon_eq_entropy]
  unfold Wire.cost localCost at d
  rwa [eq, add_sub_sub_cancel] at d

/-- Exact agreement when the common observation accounts for all the
mutual information. Examples include independent, nested and split readings. -/
theorem exact_agreement (u : Uniform E) (fw : Refines f w) (gw : Refines g w)
    (sat : shannon f + shannon g = shannon (f ⊔ᵣ g) + shannon w) :
    - Arena.entropy (A.read f 1) g = shannon w ∧
      P.pairing.pair (info X (f ∘ E)) (info X (g ∘ E)) = shannon w := by
  obtain ⟨a, b⟩ := both X P A u fw gw
  have h := sub_nonneg.mpr (shannon_mono (.fst : Refines (f ⊔ᵣ g) f))
  have t := sub_le_sub_left (shannon_mono fw) (shannon (f ⊔ᵣ g))
  have ha := a.saturated h t (by linarith)
  have hb := b.saturated h t (by linarith)
  unfold Wire.cost at ha
  unfold localCost at hb
  have eq : entropy (g ∘ E) = shannon g := by
    let := Fintype.ofFinite Ω
    rw [u.entropy_comp, shannon_eq_entropy]
  constructor <;> linarith

theorem order (u : Uniform E) (f : Ω → α) (g : Ω → β) :
    (Wire.cost A f g = 0 ↔ Refines f g) ∧ (localCost X P E f g = 0 ↔ Refines f g) := by
  let := Fintype.ofFinite Ω
  obtain ⟨a, b⟩ := both X P A u (f := f) (g := g) (w := fun _ => ()) .const .const
  have hh := sub_nonneg.mpr (shannon_mono (.fst : Refines (f ⊔ᵣ g) f))
  have test : shannon (f ⊔ᵣ g) - shannon f = 0 ↔ Refines f g := by
    rw [shannon_eq_entropy, shannon_eq_entropy]
    change univ.entropy (fun t => (f t, g t)) - univ.entropy f = 0 ↔ _
    rw [entropy_prod_eq, add_sub_cancel_left, cond_zero]
    exact ⟨fun h _ _ e => h e, fun h _ _ e => h e⟩
  exact ⟨(a.zero_iff hh).trans test, (b.zero_iff hh).trans test⟩

end V87
