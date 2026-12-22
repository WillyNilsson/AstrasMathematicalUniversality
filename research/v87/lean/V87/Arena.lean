import V87.Interface
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus

open Function Finset Discrete Real
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open OAI.NumberTheory.Transcendence.Schanuel.CAT
open OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped NNReal Alphabet

namespace V87

/-!
Transfer back to OpenAI's full Arena at time one. The digit prime can be
arbitrary. The proof uses the distances of reading rays, the product law,
and the action of bijections. In particular it uses no separate calculus
or defect axiom.
-/

namespace Wire

set_option linter.concreteInstances false

variable [Digit] (A : Arena) {Ω Λ α β : Type} [Alphabet Ω] [Alphabet Λ]

/-- Reading a statistic and its renamings has the same effect. -/
theorem equal {f : Ω → α} {g : Ω → β} (fg : ∀ i j, f i = f j ↔ g i = g j) :
    A.read f 1 = A.read g 1 := by
  have a : Refines f g := fun {i j} e => (fg i j).mp e
  have b : Refines g f := fun {i j} e => (fg i j).mpr e
  have d := A.dist_read_of_refines a (show (0 : ℝ) ≤ 1 by norm_num)
  rw [shannon_eq a b, sub_self, mul_zero] at d
  exact dist_eq_zero.mp (sq_eq_zero_iff.mp d)

theorem left (f : Ω → α) :
    A.read (f ∘ (Prod.fst : Ω × Λ → Ω)) 1 = A.read f 1 ⊠ A.read (fun _ : Λ => ()) 1 := by
  rw [← A.read_pair _ _ zero_le_one]
  exact equal A (by simp)

theorem right :
    A.read (Prod.snd : Ω × Λ → Λ) 1 = A.read (fun _ : Ω => ()) 1 ⊠ A.read (id : Λ → Λ) 1 := by
  rw [← A.read_pair _ _ zero_le_one]
  exact equal A (by simp)

private theorem dist_empty (f : Ω → α) :
    dist (A.read f 1) (A.read (fun _ : Ω => ()) 1) ^ 2 = shannon f := by
  have h : Refines f (fun _ => ()) := fun _ _ _ => rfl
  rw [A.dist_read_of_refines h zero_le_one, shannon_const, one_pow, one_mul, sub_zero]

private theorem height [Fintype Ω] (f : Ω → α) :
    dist (A.read f 1) (A.anchor Ω 0) ^ 2 = univ.entropy f := by
  have h := A.dist_read_sq f (show (0 : ℝ) ≤ 1 by norm_num) le_rfl
  simpa only [A.read_zero, sub_zero, one_pow, one_mul, shannon_eq_entropy] using h

private theorem sphere [Fintype Ω] (f : Ω → α) :
    4 * dist (A.read f 1) (A.anchor Ω (1/2)) ^ 2 = log (Fintype.card Ω) := by
  have h := A.dist_shift_sq (A.anchor Ω 0) (A.read f 1) (1/2)
  rw [A.shift_anchor, zero_add, dist_comm (A.anchor Ω (1/2)), dist_comm (A.anchor Ω 0),
    height A f, A.length_anchor, A.length_read f zero_le_one, shannon_eq_entropy,
    Schanuel.width, Nat.card_eq_fintype_card] at h
  linarith

/-- Adding an unused independent coordinate and relabeling preserves distances. -/
private theorem pull {l : Λ → Ω} (hl : IsBalanced l) (f : Ω → α) (g : Ω → β) :
    dist (A.read (f ∘ l) 1) (A.read (g ∘ l) 1) ^ 2 =
      dist (A.read f 1) (A.read g 1) ^ 2 := by
  obtain ⟨C, r, hr⟩ := hl
  let e := Equiv.ofBijective (fun w => (l w, r w)) hr
  have : Alphabet C := Alphabet.of_dvd (Y := Λ) (by
    rw [Nat.card_congr e, Nat.card_prod]
    exact dvd_mul_left _ _)
  have change (B : Type) (z : Ω → B) :
      A.read (z ∘ l) 1 = run e.symm (A.read (z ∘ (Prod.fst : Ω × C → Ω)) 1) := by
    rw [A.run_read _ _ zero_le_one]
    rfl
  rw [change _ f, change _ g, dist_run, left, left, sq_pack, dist_self]
  ring

/-- Totalize the distance by zero on types outside the permitted alphabets.
No law is required or invoked on such a type. -/
private noncomputable def distance {S : Type} (f : S → α) (g : S → β) : ℝ := by
  classical
  exact if _ : Alphabet S then dist (A.read f 1) (A.read g 1) ^ 2 else 0

private theorem value (f : Ω → α) (g : Ω → β) :
    distance A f g = dist (A.read f 1) (A.read g 1) ^ 2 := by
  rw [distance, dite_eq_left (inferInstance : Alphabet Ω)]

noncomputable def system : Measurements where
  On := Alphabet
  prod := by intro S T _ _; infer_instance
  D := fun f g => distance A f g
  nested := by
    intro S X Y _ _ f g ok sub
    have fg : Refines f g := fun _ _ e => sub e
    rw [value, A.dist_read_of_refines fg zero_le_one, shannon_eq_entropy,
      shannon_eq_entropy, one_pow, one_mul]
  pull := by
    intro S T X Y _ _ _ _ l ok ok' hl f g
    rw [value, value, pull A hl]
  double := by
    intro S X Y _ _ ok f g
    rw [value, value, A.read_pair f f zero_le_one, A.read_pair g g zero_le_one, sq_pack, two_mul]
  realize := by
    intro S _ _ ok
    exact ⟨A S, inferInstance, inferInstance, A.anchor S 0, A.anchor S (1/2),
      fun {_} f => A.read f 1, fun f g => value A f g, fun f => height A f, fun f => sphere A f⟩

noncomputable def inputs : Measurements.Inputs (system A) where
  radix := Digit.val
  large := Digit.prime.one_lt
  bins n := inferInstanceAs (Alphabet (Fin (Digit.val ^ n)))
  independent := by
    intro S T Y _ _ _ _ s t f
    change Alphabet S at s
    change Alphabet T at t
    change distance A _ _ = _
    rw [value, left, right, sq_pack, dist_empty, dist_comm (A.read (fun _ : T => ()) 1),
      dist_empty, shannon_id, shannon_eq_entropy, isBalanced_fst.entropy_comp, Schanuel.width,
      Nat.card_eq_fintype_card]

/-- Variation of information is a lower bound for every Arena, for every
digit prime. The output alphabets are arbitrary. -/
theorem lower (f : Ω → α) (g : Ω → β) :
    2 * shannon (f ⊔ᵣ g) - shannon f - shannon g ≤ dist (A.read f 1) (A.read g 1) ^ 2 := by
  let := Fintype.ofFinite Ω
  have h := Measurements.finite_pair (inputs A) (inferInstanceAs (Alphabet Ω)) f g
  rw [shannon_eq_entropy, shannon_eq_entropy, shannon_eq_entropy, ← value A]
  exact h

end Wire
end V87
