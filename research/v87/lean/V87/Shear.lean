import V87.Transport

open Function Finset Real Discrete
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.Schanuel.CAT
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped NNReal Alphabet

namespace V87.Wire
open V87.Shear

set_option linter.concreteInstances false

variable [Digit] (A : Arena) {Ω B α : Type} [Alphabet Ω] [Alphabet B]

variable [AddCommGroup B] (f : Ω → B) (g : Ω → α)

/-- The movement of the actual OpenAI shear on a time-one reading
against a full target. The input and the offset need not be uniform. -/
theorem displacement_lower [Fintype Ω] : 2 * univ.condEntropy f g ≤
    Arena.displacement f (A.read g 1) (A.read (id : B → B) 1) ^ 2 := by
  let := Fintype.ofFinite B
  rw [movement]
  have bd := lower A (before g) (after f g)
  rw [shannon_eq_entropy, shannon_eq_entropy, shannon_eq_entropy] at bd
  change 2 * univ.entropy (fun t => (before g t, after f g t)) -
      univ.entropy (before g) - univ.entropy (after f g) ≤ _ at bd
  rw [joint, same_entropy] at bd
  linarith

/-- A lower bound in the upstream wire notation, with no auxiliary spaces
or operations in the statement. -/
theorem defect_lower : (unif Ω).CE f g ≤
    Arena.defect f (A.read g 1) (A.read (id : B → B) 1) := by
  let := Fintype.ofFinite Ω
  rw [Law.CE, Law.H_pair_comm (unif Ω) f g]
  change shannon (g ⊔ᵣ f) - shannon g ≤ _
  rw [shannon_eq_entropy, shannon_eq_entropy]
  change univ.entropy (fun t => (g t, f t)) - univ.entropy g ≤ _
  rw [entropy_prod_eq, add_sub_cancel_left]
  linarith [displacement_lower A f g, defect_upper A f g]

/-- The gate fixes the state exactly when its input determines its offset. -/
theorem displacement_zero_iff :
    Arena.displacement f (A.read g 1) (A.read (id : B → B) 1) = 0 ↔ Refines g f := by
  constructor
  · intro zero
    let := Fintype.ofFinite Ω
    have le := displacement_lower A f g
    rw [zero] at le
    have eq := cond_zero.mp (show univ.condEntropy f g = 0 by linarith [cost_nonneg f g])
    exact fun _ _ e => eq e
  · intro known
    rw [movement, equal A (factor f g (fun _ _ h => known h)), dist_self]

/-- Sharp zero test for the actual OpenAI entropy defect. -/
theorem defect_zero_iff :
    Arena.defect f (A.read g 1) (A.read (id : B → B) 1) = 0 ↔ Refines g f := by
  rw [← displacement_zero_iff A f g]
  have le := defect_upper A f g
  have hi := cost_upper A f g
  constructor
  · intro h
    rw [h] at le
    nlinarith
  · intro h
    rw [h, mul_zero] at hi
    rw [h] at le
    linarith

/-- The conditioning statistic can be arbitrarily uneven. If the
offset is not determined, the lower bound is strictly positive. -/
theorem strict (miss : ¬ Refines g f) :
    0 < (unif Ω).CE f g ∧ (unif Ω).CE f g ≤
      Arena.defect f (A.read g 1) (A.read (id : B → B) 1) := by
  refine ⟨?_, defect_lower A f g⟩
  let := Fintype.ofFinite Ω
  rw [Law.CE, Law.H_pair_comm (unif Ω) f g]
  change 0 < shannon (g ⊔ᵣ f) - shannon g
  rw [shannon_eq_entropy, shannon_eq_entropy]
  change 0 < univ.entropy (fun t => (g t, f t)) - univ.entropy g
  rw [entropy_prod_eq, add_sub_cancel_left]
  exact (cost_nonneg f g).lt_of_ne fun e => miss (fun _ _ h => (cond_zero.mp e.symm) h)

end V87.Wire
