import V88.TightWeights

/-! No change in the integral row module of the chosen subset. -/
namespace V88.Tight
open Finset Submodule Match

variable {A V I R : Type} [Fintype A] [AddCommGroup V] [CommRing R] [Module R V]
  {n : ℕ} (v : Weights n) (w : Weights 1) (a : A → V) (z : I → A → ℤ)

omit [Fintype A] in
theorem mul_mem (U : Submodule R V) {x : V} (hx : x ∈ U) (t : ℕ) : t • x ∈ U := by
  rw [← Nat.cast_smul_eq_nsmul R]
  exact U.smul_mem _ hx

omit [Fintype A] in
theorem int_mem (U : Submodule R V) {x : V} (hx : x ∈ U) (t : ℤ) : t • x ∈ U := by
  rw [← Int.cast_smul_eq_zsmul R]
  exact U.smul_mem _ hx

theorem deep (U : Submodule R V) (h : ∀ i, n • a i ∈ U)
    (x : A → ℤ) (p : Part A) : n • block a x p ∈ U := by
  have t (i j) : n • x i • a j ∈ U := by
    rw [smul_comm]
    exact int_mem U (h j) _
  rcases p with _|⟨i,j⟩
  · change n • row a x ∈ U
    rw [row,Finset.smul_sum]
    exact U.sum_mem fun i _ => t i i
  change n • (x i • a j - x j • a i) ∈ U
  rw [smul_sub]
  exact U.sub_mem (t i j) (t j i)

def originals (a : A → V) (z : I → A → ℤ) (c : I → Bool) : Set V :=
   {y | ∃ i, c i = true ∧ y = row a (z i)}

theorem preserve (c : I → Bool)
    (h : ∀ i, n • a i ∈ span R (originals a z c)) :
    span R (Set.range (augmented v w a z c)) = span R (originals a z c) := by
  let U := span R (originals a z c)
  apply le_antisymm
  · apply span_le.mpr
    rintro _ ⟨⟨i,p,k⟩,rfl⟩
    change weight v w (c i) p k • block a (z i) p ∈ U
    have low (q : Part A) : back w n k • block a (z i) q ∈ U := by
      rw [back,mul_comm,mul_smul]
      exact mul_mem U (deep a U h _ _) _
    cases hc : c i
    · cases p <;> exact low _
    rcases p with b|q
    · exact mul_mem U (subset_span (show row a (z i) ∈ originals a z c from ⟨i,hc,rfl⟩)) _
    exact low _
  apply span_le.mpr
  rintro _ ⟨i,hc,rfl⟩
  let W := span R (Set.range (augmented v w a z c))
  have g (k : Slot) : v.a k • row a (z i) ∈ W := by
    apply subset_span
    exact ⟨(i, Sum.inl true, k),by simp [augmented,weight,block,hc]⟩
  have t := W.sub_mem (g (1,true)) (g (0,true))
  rw [v.next,v.unit,add_smul,one_smul,add_comm,add_sub_cancel_right] at t
  exact t

end V88.Tight
