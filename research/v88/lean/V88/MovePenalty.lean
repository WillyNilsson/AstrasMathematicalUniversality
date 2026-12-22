import V88.MoveMany

/-! Compactness turns a strict upper bound on the zero set into a
finite penalty estimate over the full space. -/
namespace V88.Move
open Finset
noncomputable section

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X]

theorem penalty (f : I → X → ℝ)
    (nn : ∀ i x, 0 ≤ f i x) (fc : ∀ i, Continuous (f i))
    {u : X → ℝ} (uc : Continuous u) {b : ℝ}
    (exact_bound : ∀ x, (∀ i, f i x = 0) → u x < b) :
    ∃ (s : Finset I) (C : ℝ), 0 ≤ C ∧ ∀ x, u x ≤ b+C*∑ i ∈ s, f i x := by
  classical
  let V (t : Finset I × ℕ) := {x : X | u x < b + t.2 * ∑ i ∈ t.1, f i x}
  have vo (t) : IsOpen (V t) :=
    isOpen_lt uc (continuous_const.add
      (continuous_const.mul (continuous_finsetSum _ (fun i _ => fc i))))
  have cov : Set.univ ⊆ ⋃ t, V t := by
    intro x _
    apply Set.mem_iUnion.mpr
    by_cases h : ∀ i, f i x = 0
    · exact ⟨(∅,0),by simpa [V] using exact_bound x h⟩
    push Not at h
    obtain ⟨i,p⟩ := h
    have q := (nn i x).lt_of_ne p.symm
    obtain ⟨k,hk⟩ := exists_nat_gt ((u x-b)/f i x)
    refine ⟨({i},k),?_⟩
    simp only [V,Set.mem_ofPred_eq,sum_singleton]
    linarith only [(div_lt_iff₀ q).mp hk]
  obtain ⟨t,ht⟩ := isCompact_univ.elim_finite_subcover _ vo cov
  obtain ⟨N,hN⟩ := (t.image Prod.snd).exists_le
  refine ⟨t.biUnion Prod.fst,N,by positivity,fun x => ?_⟩
  obtain ⟨z,hz⟩ := Set.mem_iUnion.mp (ht (Set.mem_univ x))
  obtain ⟨a,p⟩ := Set.mem_iUnion.mp hz
  change u x < b+z.2*∑ i ∈ z.1, f i x at p
  apply p.le.trans
  have bnd := hN _ (mem_image_of_mem Prod.snd a)
  have sub : z.1 ⊆ t.biUnion Prod.fst := fun i hi => mem_biUnion.mpr ⟨z,a,hi⟩
  exact add_le_add_right (mul_le_mul (by exact_mod_cast bnd)
    (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => nn i _))
    (sum_nonneg (fun i _ => nn i _)) (by positivity)) _

end
end V88.Move
