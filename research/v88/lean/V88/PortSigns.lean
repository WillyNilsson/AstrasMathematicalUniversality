import V88.Signs
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-! Average over independent sign masks before averaging the permutations.
A different internal assignment differs at some port. Its cross term
vanishes, even for an underlying graph with loops. -/

namespace V88.Ports

open Finset
open scoped Classical

variable {I A : Type} [Fintype I] [Fintype A]

def sg (b : Bool) : ℝ := if b then 1 else -1

theorem flip_sg (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

def phase (s : I → A → Bool) (x : I → A) : ℝ := ∏ i, sg (s i (x i))

theorem toggle {a b : A} (h : a ≠ b) :
    ∑ s : A → Bool, sg (s a) * sg (s b) = 0 := by
  classical
  let f (s : A → Bool) := Function.update s a (!s a)
  have he (s : A → Bool) : f (f s) = s := by
    funext j
    by_cases hj : j = a <;> simp [f,hj]
  let e : (A → Bool) ≃ (A → Bool) := ⟨f,f,he,he⟩
  have hh := Equiv.sum_comp e (fun s => sg (s a) * sg (s b))
  have neg (s : A → Bool) : sg (e s a)*sg (e s b) = -(sg (s a)*sg (s b)) := by
    change sg (f s a)*sg (f s b) = _
    simp [f,h.symm,flip_sg]
  simp_rw [neg] at hh
  rw [sum_neg_distrib] at hh
  exact neg_eq_self.mp hh

theorem orthogonal {x y : I → A} (h : x ≠ y) :
    ∑ s : I → A → Bool, phase s x * phase s y = 0 := by
  classical
  unfold phase
  simp_rw [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (i : I) (s : A → Bool) => sg (s (x i)) * sg (s (y i)))]
  obtain ⟨j,hj⟩ := Function.ne_iff.mp h
  exact prod_eq_zero (mem_univ j) (toggle hj)

theorem diagonal (x : I → A) :
    ∑ s : I → A → Bool, phase s x * phase s x = (Fintype.card (I → A → Bool) : ℝ) := by
  have sq (b : Bool) : sg b * sg b = 1 := by cases b <;> simp [sg]
  simp [phase, ← prod_mul_distrib, sq]

end V88.Ports
