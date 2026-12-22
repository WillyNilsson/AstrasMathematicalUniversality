import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Analysis.Normed.Field.Basic

/-! A nonzero row replacement has at least one summand whose value
at a nonarchimedean absolute value is no smaller. -/

namespace V88.Valued

open Matrix Finset

variable {K n : Type} [Field K] [Fintype n] [DecidableEq n]
    (v : AbsoluteValue K ℝ)

theorem major {I : Type} (hv : IsNonarchimedean v) (s : Finset I) (f : I → K)
    (h : ∑ i ∈ s, f i ≠ 0) : ∃ i ∈ s, v (∑ j ∈ s, f j) ≤ v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert a s ha ih =>
    rw [sum_insert ha]
    by_cases hz : ∑ i ∈ s,f i = 0
    · exact ⟨a,mem_insert_self _ _,by rw [hz,add_zero]⟩
    obtain ⟨i,hi,lt⟩ := ih hz
    rcases le_total (v (∑ j ∈ s, f j)) (v (f a)) with l | l
    · exact ⟨a,mem_insert_self _ _,(hv _ _).trans (max_le le_rfl l)⟩
    exact ⟨i,mem_insert_of_mem hi,(hv _ _).trans (max_le (l.trans lt) lt)⟩

theorem det_expand (A B : Matrix n n K) (j : n) (c : n → K) :
    (A.updateRow j (∑ i, c i • B i)).det =
      ∑ i, c i * (A.updateRow j (B i)).det := by
  simp_rw [← det_updateRow_smul]
  exact (detRowAlternating : (n → K) [⋀^n]→ₗ[K] K).toMultilinearMap.map_update_sum
    univ j (fun i => c i • B i) A

theorem major_term (hv : IsNonarchimedean v) (A B : Matrix n n K) (j : n)
    (c : n → K) (u : n → K) (d : u = ∑ i, c i • B i)
    (h : (A.updateRow j u).det ≠ 0) :
    ∃ i, c i ≠ 0 ∧ (A.updateRow j (B i)).det ≠ 0 ∧
      Real.log (v (A.updateRow j u).det) ≤
        Real.log (v (c i)) + Real.log (v (A.updateRow j (B i)).det) := by
  have t := det_expand A B j c
  rw [← d] at t
  obtain ⟨i,_,hi⟩ := major v hv univ _ (t ▸ h :
    (∑ i, c i * (A.updateRow j (B i)).det) ≠ 0)
  rw [← t, v.map_mul] at hi
  have hp := v.pos h
  have ne := ne_of_gt (hp.trans_le hi)
  have hc : c i ≠ 0 := by
    intro e
    simp [e] at ne
  have hm : (A.updateRow j (B i)).det ≠ 0 := by
    intro e
    simp [e] at ne
  refine ⟨i,hc,hm,?_⟩
  rw [← Real.log_mul (v.pos hc).ne' (v.pos hm).ne']
  exact Real.log_le_log hp hi

theorem coordinates (B : Matrix n n K) (u : n → K) (hb : B.det ≠ 0) :
    ∃ c : n → K, u = ∑ i, c i • B i := by
  refine ⟨u ᵥ* B⁻¹, ?_⟩
  rw [← vecMul_eq_sum,vecMul_vecMul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hb),vecMul_one]

end V88.Valued
