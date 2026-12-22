import V88.WeightCut

/-! All weights and all integer probes are fixed before the loss
functions are specified. The single choice in the conclusion may
depend on the expression and the threshold. -/
namespace V88.Stable
open V88.Stable.Tree
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [TopologicalSpace Ω] [CompactSpace Ω]

theorem products (f : ι → ℝ) {t : Tree ι} (ok : smooth t) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ u, charge f u t = ∑ i, a i*u i) ∧
    ∀ d : Ω → ℝ → ι → ℝ, (∀ p i, Rising (fun r => d p r i)) →
      (∀ p r, 0 < r → ∀ i, 0 ≤ d p r i) →
      (∀ i r, 0 < r → Continuous (fun p => d p r i)) → ∀ C : ℝ,
      (Achievable (fun p => branch f t (d p)) C ↔
       ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ Achievable (probe d a n) ((n+overhead a)*C)) ∧
      (Achievable (fun p => branch f t (d p)) C →
       ∃ p, ∀ n : ℕ, Below (probe d a n p) ((n+overhead a)*C)) := by
  obtain ⟨a,pos,eq⟩ := weights f t
  refine ⟨a,pos,eq,fun d inc nn cont C => ?_⟩
  have work := direct (C := C) ok inc nn cont pos eq
  refine ⟨⟨?_,back ok nn cont pos eq⟩,work⟩
  intro test N
  obtain ⟨p,hp⟩ := work test
  exact ⟨N,le_rfl,fun r h => ⟨p,hp N r h⟩⟩

end
end V88.Stable
