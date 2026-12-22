import V88.FirstTilt
import V88.PortRMS

/-! A pair of independently signed permutations, on both sides
of a real two-input gate. They preserve the ideal crossing.
The expected squared norm of an output has an exact factor. -/
namespace V88.ReverseCut
open Finset Ports
open scoped Classical
noncomputable section

variable {A : Type} [Fintype A] [AddCommGroup A]

abbrev Pair (A : Type) := A × A
abbrev Mask (A : Type) := Bool → A → Bool

def read (i : Pair A) (b : Bool) : A := if b then i.2 else i.1

omit [Fintype A] [AddCommGroup A] in
theorem inject : Function.Injective (read (A := A)) := by
  intro i j h
  exact Prod.ext (congrFun h false) (congrFun h true)

def gate (T : Pair A → Pair A → ℝ) (s : Mask A) (t i j : Pair A) :=
  phase s (read i) * (T (i+t) (j+t) * phase s (read j))

omit [Fintype A] [AddCommGroup A] in
theorem phase_sq (s : Mask A) (i : Pair A) : (phase s (read i))^2 = 1 := by
  unfold phase
  rw [← prod_pow]
  exact prod_eq_one fun b _ => by unfold sg; split <;> norm_num

omit [Fintype A] in
theorem crossing [DecidableEq A] (s : Mask A) (t i j : Pair A) :
    gate (fun a b => if a = b then 1 else 0) s t i j = if i = j then 1 else 0 := by
  by_cases e : i = j
  · subst j
    simpa [gate, sq] using phase_sq s i
  · simp [gate,e]

-- Match the generic finite-function instance in Ports.mass.
local instance (priority := high) : DecidableEq Bool :=
  fun i j => Classical.propDecidable (i = j)

theorem row (T : Pair A → Pair A → ℝ) (x : Pair A → ℝ) (t i : Pair A) :
    (∑ s : Mask A, (∑ j, gate T s t i j * x j)^2) =
      Fintype.card (Mask A) * ∑ j, (T (i+t) (j+t)*x j)^2 := by
  refine Eq.trans ?_ (Ports.mass read inject (fun j => T (i+t) (j+t)*x j))
  apply sum_congr rfl
  intro s _
  have aux (j : Pair A) : gate T s t i j * x j =
      phase s (read i) * (phase s (read j)*(T (i+t) (j+t)*x j)) := by
    unfold gate; ring
  simp_rw [aux]
  rw [← mul_sum, mul_pow, phase_sq, one_mul]

theorem shift_energy (T : Pair A → Pair A → ℝ) (j : Pair A) :
    (∑ t, ∑ i, T (i+t) (j+t)^2) = ∑ i, ∑ k, T i k ^ 2 := by
  have move (t : Pair A) : (∑ i, T (i+t) (j+t)^2) = ∑ i, T i (j+t)^2 :=
    Equiv.sum_comp (Equiv.addRight t) (fun i => T i (j+t)^2)
  simp_rw [move]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => Equiv.sum_comp (Equiv.addLeft j) (fun k => T i k ^ 2)

theorem energy (T : Pair A → Pair A → ℝ) (x : Pair A → ℝ) :
    (∑ t, ∑ i, ∑ s : Mask A, (∑ j, gate T s t i j * x j)^2) =
        Fintype.card (Mask A) * (∑ i, ∑ k, T i k ^ 2) * ∑ j, x j ^ 2 := by
  simp_rw [row T x, mul_pow, ← mul_sum]
  have aux (t : Pair A) :
      (∑ i, ∑ j, T (i+t) (j+t)^2*x j^2) = ∑ j, (∑ i, T (i+t) (j+t)^2)*x j^2 := by
    rw [sum_comm]
    simp_rw [sum_mul]
  simp_rw [aux]
  rw [sum_comm]
  simp_rw [← sum_mul, shift_energy T, ← mul_sum, mul_assoc]

end
end V88.ReverseCut
