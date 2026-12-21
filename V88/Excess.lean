import V88.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Dimension in one ambient space. The excess of the sum of the dimensions
over the dimension of the join increases under simultaneous enlargement.
-/

open Finset
open scoped Classical

noncomputable section

namespace V88.Slab

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

local notation "𝕊" => Submodule K V

/-- Work with integer dimensions to avoid truncated subtraction. -/
def h (A : 𝕊) : ℤ := Module.finrank K A

/-- Dimension of the image of A in the quotient by B. -/
def rk (A B : 𝕊) := h A - h (A ⊓ B)

theorem monotone {A B : 𝕊} (le : A ≤ B) : h A ≤ h B :=
  Int.ofNat_le.mpr (Submodule.finrank_mono le)

theorem modular (A B : 𝕊) : h (A ⊔ B) + h (A ⊓ B) = h A + h B := by
  unfold h
  exact_mod_cast A.finrank_sup_add_finrank_inf_eq B

theorem rk_eq (A B : 𝕊) : rk A B = h (A ⊔ B) - h B := by
  unfold rk
  linarith [modular A B]

omit [FiniteDimensional K V] in
theorem rk_zero {A B : 𝕊} (hAB : A ≤ B) : rk A B = 0 := by
  simp [rk, inf_eq_left.mpr hAB]

omit [FiniteDimensional K V] in
@[simp] theorem rk_self (A : 𝕊) : rk A A = 0 := rk_zero le_rfl

def excess (s : Finset I) (P : I → 𝕊) : ℤ := (∑ i ∈ s, h (P i)) - h (s.sup P)

theorem excess_insert (s : Finset I) (P : I → 𝕊) {i : I} (hi : i ∉ s) :
    excess (insert i s) P = excess s P + h (P i ⊓ s.sup P) := by
  simp only [excess, sum_insert hi, sup_insert]
  linarith [modular (P i) (s.sup P)]

theorem excess_le {P Q : I → 𝕊} (s : Finset I) (sub : ∀ i, P i ≤ Q i) :
    excess s P ≤ excess s Q := by
  induction s using Finset.induction_on with
  | empty => simp [excess]
  | @insert i s hi ih =>
    rw [excess_insert s P hi, excess_insert s Q hi]
    have m : s.sup P ≤ s.sup Q :=
      Finset.sup_le fun j hj => (sub j).trans (Finset.le_sup hj)
    exact add_le_add ih (monotone (inf_le_inf (sub i) m))

theorem join_bound (s : Finset I) (P : I → 𝕊) {A : 𝕊}
    (ne : s.Nonempty) (sub : ∀ i ∈ s, A ≤ P i) :
    h (s.sup P) + ((s.card : ℤ) - 1) * h A ≤ ∑ i ∈ s, h (P i) := by
  let Q (i : I) := P i ⊓ A
  have cmp : excess s Q ≤ excess s P := excess_le s fun _ => inf_le_left
  have eq (i : I) (hi : i ∈ s) : Q i = A := inf_eq_right.mpr (sub i hi)
  have supQ : s.sup Q = A := by
    rw [Finset.sup_congr (rfl : s = s) eq, sup_const ne]
  have sumQ : ∑ i ∈ s, h (Q i) = (s.card : ℤ) * h A := by
    rw [sum_congr rfl (fun i hi => congrArg h (eq i hi)), sum_const, nsmul_eq_mul]
  unfold excess at cmp
  rw [sumQ, supQ] at cmp
  linarith

end V88.Slab
