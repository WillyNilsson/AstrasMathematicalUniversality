import V88.WeightTogether

/-! No mixing of the optimizers of separate leaves. -/
namespace V88.Stable
open V88.Stable.Tree Finset
noncomputable section

variable {ι Ω : Type*} [Fintype ι] [TopologicalSpace Ω] [CompactSpace Ω]
  {d : Ω → ℝ → ι → ℝ} {a f L : ι → ℝ} {t : Tree ι}

theorem joint (ok : smooth t) (inc : ∀ p i, Rising (fun r => d p r i))
    (cont : ∀ i r, 0 < r → Continuous (fun p => d p r i))
    (low : ∀ p i b, Below (fun r => d p r i) b → L i ≤ b)
    (pa : ∀ i, 0 < a i) (eq : ∀ u, charge f u t = ∑ i, a i*u i) :
    Achievable (fun p => branch f t (d p)) (∑ i, a i*L i) ↔
      ∃ p, ∀ i, Below (fun r => d p r i) (L i) := by
  rw [optimize f ok inc cont]
  constructor
  · rintro ⟨p,h⟩
    refine ⟨p,simultaneous (inc p) (low p) pa ?_⟩
    intro r pr
    have b := h r pr
    rwa [weighted,eq] at b
  · rintro ⟨p,h⟩
    refine ⟨p,fun r pr => ?_⟩
    rw [weighted,eq]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i r pr) (pa i).le

theorem no_loss (ok : smooth t) (inc : ∀ p i, Rising (fun r => d p r i))
    (cont : ∀ i r, 0 < r → Continuous (fun p => d p r i))
    (nn : ∀ p r, 0 < r → ∀ i, 0 ≤ d p r i)
    (pa : ∀ i, 0 < a i) (eq : ∀ u, charge f u t = ∑ i, a i*u i) :
    Achievable (fun p => branch f t (d p)) 0 ↔
      ∃ p, ∀ i r, 0 < r → d p r i = 0 := by
  have b (p : Ω) (i : ι) (c : ℝ) (h : Below (fun r => d p r i) c) : 0 ≤ c :=
    (nn p 1 one_pos i).trans (h 1 one_pos)
  have e := joint ok inc cont (L := fun _ => 0) b pa eq
  simp only [mul_zero,sum_const_zero] at e
  rw [e]
  exact exists_congr fun p => ⟨fun h i r pr => (h i r pr).antisymm (nn p r pr i),
    fun h i r pr => (h i r pr).le⟩

end
end V88.Stable
