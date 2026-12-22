import V88.ContactMass
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A finite signed input and its mass after grouping equal images.
Each map need be injective only outside its own exceptional set. -/
namespace V88.View
open Finset
noncomputable section

variable {X Y I : Type*} [DecidableEq Y]

def push (s : Finset X) (w : X → ℝ) (f : X → Y) (y : Y) : ℝ :=
  ∑ x ∈ s, if f x = y then w x else 0

def size (s : Finset X) (w : X → ℝ) (f : X → Y) : ℝ :=
  ∑ y ∈ s.image f, |push s w f y|

theorem sum_push (s : Finset X) (w : X → ℝ) (f : X → Y) (φ : Y → ℝ) :
    (∑ y ∈ s.image f, φ y * push s w f y) = ∑ x ∈ s, φ (f x) * w x := by
  simp only [push,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x hx
  simp [mul_ite,mem_image_of_mem f hx]

theorem contraction (s : Finset X) (w : X → ℝ) (f : X → Y) :
    size s w f ≤ ∑ x ∈ s, |w x| := by
  have ht := sum_push s (fun x => |w x|) f (fun _ => 1)
  simp only [one_mul] at ht
  rw [← ht]
  apply sum_le_sum
  intro y _
  unfold push
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro x _
  split <;> simp

theorem test (s : Finset X) (w : X → ℝ) (f : X → Y) (φ : Y → ℝ)
    (norm : ∀ y, |φ y| = 1) :
    (∑ x ∈ s, φ (f x) * w x) ≤ size s w f := by
  rw [← sum_push]
  apply sum_le_sum
  intro y _
  apply le_trans (le_abs_self _)
  rw [abs_mul,norm,one_mul]

theorem outside (s : Finset X) (w : X → ℝ) (f : X → Y) (G : X → Prop)
    [DecidablePred G] (inj : ∀ x x', G x → G x' → f x = f x' → x = x') :
    (∑ x ∈ s, |w x|) - 2*∑ x ∈ s, (if G x then 0 else |w x|) ≤ size s w f := by
  classical
  let φ : Y → ℝ := fun y => if ∃ t, G t ∧ f t = y ∧ 0 ≤ w t then 1 else -1
  have hn (y : Y) : |φ y| = 1 := by unfold φ; split <;> simp
  apply le_trans _ (test s w f φ hn)
  rw [mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro x _
  by_cases hg : G x
  · rw [ite_eq_left hg]
    rcases le_or_gt 0 (w x) with hw|hw
    · have eq : φ (f x) = 1 := ite_eq_left ⟨x,hg,rfl,hw⟩
      simp [abs_of_nonneg hw,eq]
    have eq : φ (f x) = -1 := by
      apply ite_eq_right
      rintro ⟨t,gt,he,ht⟩
      rw [inj t x gt hg he] at ht
      exact hw.not_ge ht
    simp [abs_of_neg hw,eq]
  rw [ite_eq_right hg]
  have low := neg_abs_le (φ (f x)*w x)
  rw [abs_mul,hn,one_mul] at low
  linarith

omit [DecidableEq Y] in
theorem one_bad (T : Finset I) (G : I → X → Prop)
    [∀ i, DecidablePred (G i)]
    (disj : ∀ i ∈ T, ∀ j ∈ T, ∀ x, ¬G i x → ¬G j x → i = j)
    (x : X) (w : X → ℝ) :
    (∑ i ∈ T, if G i x then 0 else |w x|) ≤ |w x| := by
  by_cases he : ∃ i ∈ T, ¬G i x
  · obtain ⟨i,hi,hx⟩ := he
    rw [sum_eq_single_of_mem i hi,ite_eq_right hx]
    intro j hj ne
    exact ite_eq_left (Classical.byContradiction fun h => ne (disj j hj i hi x h hx))
  rw [sum_eq_zero]
  · exact abs_nonneg _
  intro i hi
  exact ite_eq_left (Classical.byContradiction fun h => he ⟨i,hi,h⟩)

theorem joint (s : Finset X) (w : X → ℝ) (T : Finset I)
    (F : I → X → Y) (G : I → X → Prop) [∀ i, DecidablePred (G i)]
    (inj : ∀ i ∈ T, ∀ x x', G i x → G i x' → F i x = F i x' → x = x')
    (disj : ∀ i ∈ T, ∀ j ∈ T, ∀ x, ¬G i x → ¬G j x → i = j) :
    (T.card-2:ℝ)*(∑ x ∈ s, |w x|) ≤ ∑ i ∈ T, size s w (F i) := by
  have b := sum_le_sum (s := s) (fun x _ => one_bad T G disj x w)
  rw [sum_comm] at b
  have h := sum_le_sum (s := T) (fun i hi => outside s w (F i) (G i) (inj i hi))
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum] at h
  linarith

end
end V88.View
