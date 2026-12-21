import V87.Bridge
import V87.Height

open Function Finset Real NumberField IsDedekindDomain Discrete CatZeroCone ModP
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped NNReal RealInnerProductSpace Alphabet

namespace V87
open Shear

set_option linter.concreteInstances false

variable [Digit] (A : Arena) {Ω B α : Type} [Alphabet Ω] [Alphabet B]
variable [AddCommGroup B] (f : Ω → B) (g : Ω → α)

/-- Specialize to one of the arithmetic paper's elementary gates. -/
theorem wire_defect :
    Wire.cost A (before g) (target f) =
    Arena.defect f (A.read g 1) (A.read (id : B → B) 1) := by
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite B
  have xr : A.read (before g : Ω × B → α × B) 1 = A.read g 1 ⊠ A.read id 1 :=
    A.read_pair _ _ (show (0 : ℝ) ≤ 1 from zero_le_one)
  rw [Wire.cost, xr, Arena.defect, Arena.length_read _ _ zero_le_one, shannon_id, one_mul,
    shannon_eq_entropy, target_entropy, Schanuel.width, Nat.card_eq_fintype_card, add_comm]
  rfl

theorem signal_entropy : shannon (before g ⊔ᵣ target f) =
    shannon (before (B := B) g) + (unif Ω).CE f g := by
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite B
  rw [Law.CE, Law.H_pair_comm (unif Ω) f g]
  change _ = _ + (shannon (g ⊔ᵣ f) - shannon g)
  simp only [shannon_eq_entropy]
  change univ.entropy (fun t => (before g t, target f t)) = _ +
    (univ.entropy (fun t => (g t, f t)) - univ.entropy g)
  rw [joint_target]
  congr 1
  rw [entropy_prod_eq, add_sub_cancel_left]

theorem target_width : shannon (target f) = Schanuel.width B := by
  let := Fintype.ofFinite Ω
  let := Fintype.ofFinite B
  rw [shannon_eq_entropy, target_entropy, Schanuel.width, Nat.card_eq_fintype_card]

variable {L : Type} [Field L] [NumberField L] (X : FiltrationCone L)
  (P : HeightOneSpectrum (𝓞 L)) {E : SampleSpace → Ω × B}

omit [Digit] [Alphabet Ω] [Alphabet B] in
/-- The shift has exactly the same residual cost at every finite
place, even when f is neither determined nor independent. -/
theorem prime_invariant (Q : HeightOneSpectrum (𝓞 L)) :
    localCost X P E (before g) (target f) = localCost X Q E (before g) (target f) := by
  unfold localCost
  rw [pairing_info_eq, pairing_info_eq]

/-- Joint bounds for the actual OpenAI defect and the arithmetic pairing.
The entropy still missing is the uncertainty of the shift, given g. -/
theorem gate (u : Uniform E) :
    let h := (unif Ω).CE f g
    let q := Schanuel.width B
    let t := shannon (before (B := B) g) + h
    Bounds h q t (q - h) (Arena.defect f (A.read g 1) (A.read (id : B → B) 1)) ∧
    Bounds h q t (q - h) (localCost X P E (before g) (target f)) := by
  intro h q t
  have law := both X P A u (f := before g) (g := target f) (w := fun _ => ()) .const .const
  dsimp only at law
  rw [shannon_const, sub_zero, sub_zero, signal_entropy, target_width, wire_defect,
    add_sub_cancel_left, add_sub_add_left_eq_sub] at law
  exact law

include A in
theorem same_zero (u : Uniform E) :
    localCost X P E (before g) (target f) = 0 ↔ Refines g f := by
  obtain ⟨a, b⟩ := gate A f g X P u
  have hh : 0 ≤ (unif Ω).CE f g := by
    have h := shannon_mono (.fst : Refines (before g ⊔ᵣ target f) (before g))
    change shannon (before (B := B) g) ≤ shannon (before g ⊔ᵣ target f) at h
    rw [signal_entropy] at h
    linarith
  exact ((b.zero_iff hh).trans (a.zero_iff hh).symm).trans (Wire.defect_zero_iff A f g)

end V87
