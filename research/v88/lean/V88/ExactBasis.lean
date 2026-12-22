import V88.ExactCramer

/-! No independence hypothesis on the initial finite system.
Take a column basis and then a row basis of the restricted columns. -/
namespace V88.ExactSupport
open Finset Matrix Submodule
noncomputable section

variable {P S : Type} [Fintype S] [Fintype P]

theorem basis_bound (A : Matrix P S ℝ) (hi : ∀ i j, ∃ z : ℤ, A i j = z)
    (hA : ∀ i j, |A i j| ≤ 1) (hl : LinearIndependent ℝ A.col)
    (v : S → ℝ) (h : ∀ i, ∑ j, A i j*v j = 1) (j : S) :
    |v j| ≤ (Fintype.card S).factorial := by
  classical
  obtain ⟨K,f,hf,hs,hr⟩ := exists_linearIndependent' ℝ A.row
  let _ : Fintype K := Fintype.ofInjective f hf
  have he : Fintype.card S = Fintype.card K := by
    rw [← finrank_span_eq_card hl,← Matrix.rank_eq_finrank_span_cols,
      Matrix.rank_eq_finrank_span_row,← hs,finrank_span_eq_card hr]
  let e := Fintype.equivOfCardEq he
  let B : Matrix S S ℝ := Matrix.of fun i k => A (f (e i)) k
  have hu : IsUnit B := Matrix.linearIndependent_row_iff_isUnit.mp
    (hr.comp e e.injective)
  exact solve B (fun i => hi (f (e i))) (fun i => hA (f (e i))) hu v
    (funext fun i => h (f (e i))) j

theorem bounded (A : Matrix P S ℝ) (hi : ∀ i j, ∃ z : ℤ, A i j = z)
    (hA : ∀ i j, |A i j| ≤ 1) (u : S → ℝ) (h : ∀ i, ∑ j, A i j*u j = 1) :
    ∃ c : S → ℝ, (∀ j, |c j| ≤ (Fintype.card S).factorial) ∧
      ∀ i, ∑ j, A i j*c j = 1 := by
  classical
  obtain ⟨K,f,hf,hs,hl⟩ := exists_linearIndependent' ℝ A.col
  let _ : Fintype K := Fintype.ofInjective f hf
  have ht : (fun _ : P => (1:ℝ)) ∈ span ℝ (Set.range (A.col ∘ f)) := by
    rw [hs,mem_span_range_iff_exists_fun]
    refine ⟨u,?_⟩
    ext i
    rw [Finset.sum_apply]
    simpa [Matrix.col,mul_comm] using h i
  obtain ⟨v,hv⟩ := (mem_span_range_iff_exists_fun ℝ).mp ht
  let B : Matrix P K ℝ := Matrix.of fun i k => A i (f k)
  have he (i : P) : ∑ k, B i k * v k = 1 := by
    have hh := congrFun hv i
    rw [Finset.sum_apply] at hh
    change ∑ k, v k*A i (f k) = 1 at hh
    exact (Finset.sum_congr rfl fun k _ => mul_comm (A i (f k)) (v k)).trans hh
  have hb := basis_bound B (fun i k => hi i (f k)) (fun i k => hA i (f k)) hl v he
  let c : S → ℝ := Function.extend f v (fun _ => 0)
  have hzero (i : S) (hi : i ∉ Set.range f) : c i = 0 := by
    exact Function.extend_apply' (f := f) v (fun _ => 0) i hi
  refine ⟨c,fun i => ?_,fun i => ?_⟩
  · by_cases hf' : i ∈ Set.range f
    · obtain ⟨k,rfl⟩ := hf'
      unfold c
      rw [hf.extend_apply]
      apply (hb k).trans
      exact_mod_cast Nat.factorial_le (Fintype.card_le_of_injective f hf)
    · rw [hzero i hf',abs_zero]
      positivity
  · rw [← Fintype.sum_of_injective f hf (fun k => B i k * v k) (fun j => A i j * c j)
        (fun j hj => by rw [hzero j hj,mul_zero])
        (fun k => by unfold c; rw [hf.extend_apply]; rfl)]
    exact he i

end
end V88.ExactSupport
