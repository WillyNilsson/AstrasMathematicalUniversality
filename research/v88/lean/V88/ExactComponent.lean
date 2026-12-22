import V88.ExactProject

/-! A separated summand is removed without increasing the quadratic bound. -/
namespace V88.ExactSupport
open Finset
noncomputable section

variable {X I : Type} [Fintype X]

theorem distribute (t : Finset I) (v : I → X → ℝ) (b : I → ℝ) (u : X → ℝ) (x : X) :
    away u (fun z => ∑ i ∈ t, v i z*b i) x = ∑ i ∈ t, away u (v i) x * b i := by
  have hh : dot (fun z => ∑ i ∈ t, v i z*b i) u = ∑ i ∈ t, dot (v i) u*b i := by
    simp only [dot,Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp only [away,hh,sub_mul,Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem component {A B : X → X → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hA : Energy A a) (hB : Energy B b) (u : X → ℝ) :
    (∑ y, dot (A · y) (B · y)) ≤
      (∑ y, dot (away u (A · y)) (B · y)) + Real.sqrt (a*b) := by
  simp only [dot_left,Finset.sum_sub_distrib]
  suffices hh : (∑ y, dot (A · y) u / dot u u * dot u (B · y)) ≤ Real.sqrt (a*b) by
    linarith
  simp_rw [dot_symm (A · _) u, div_mul_eq_mul_div, div_eq_mul_inv]
  rw [← Finset.sum_mul,← div_eq_mul_inv]
  by_cases hu : dot u u = 0
  · rw [hu,div_zero]
    positivity
  have hp : 0 < dot u u := lt_of_le_of_ne (by rw [dot_self]; positivity) (Ne.symm hu)
  apply (div_le_iff₀ hp).mpr
  apply le_of_sq_le_sq _ (by positivity)
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ (fun y => dot u (A · y))
    (fun y => dot u (B · y))).trans
  rw [mul_pow,Real.sq_sqrt (by positivity),dot_self]
  exact (mul_le_mul (hA u) (hB u) (by positivity) (by positivity)).trans_eq (by ring)

end
end V88.ExactSupport
