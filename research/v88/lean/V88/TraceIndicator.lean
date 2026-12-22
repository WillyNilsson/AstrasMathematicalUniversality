import V88.TraceTail

/-! A choice of subset separates two different orbits whenever
a majority of the weight lies on the stabilizer. -/
namespace V88.TraceLoss
open Finset
noncomputable section

variable {Γ Z : Type*} [Fintype Γ]

def share (a : Γ → ℝ) (act : Γ → Z → Z) (U : Set Z) [DecidablePred (· ∈ U)]
    (z : Z) := ∑ i, if act i z ∈ U then a i else 0

theorem distinguish {a : Γ → ℝ} {act : Γ → Z → Z} {U : Set Z}
    [DecidablePred (· ∈ U)] {x y : Z} {J : Finset Γ}
    (pos : ∀ i, 0 ≤ a i) (one : ∑ i, a i = 1)
    (yes : ∀ i ∈ J, act i x ∈ U) (no : ∀ i ∈ J, act i y ∉ U) :
    2*(∑ i ∈ J, a i)-1 ≤ share a act U x - share a act U y := by
  classical
  have t : ∀ i, 2*(if i ∈ J then a i else 0) - a i ≤
      (if act i x ∈ U then a i else 0) - (if act i y ∈ U then a i else 0) := by
    intro i
    by_cases h : i ∈ J
    · simp only [ite_eq_left h,ite_eq_left (yes i h),ite_eq_right (no i h)]
      linarith
    · rw [ite_eq_right h]
      split_ifs <;> linarith [pos i]
  have z := sum_le_sum (s := univ) (fun i _ => t i)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,one,← sum_filter] at z
  simpa only [share,filter_mem_eq_inter,univ_inter] using z

end
end V88.TraceLoss
