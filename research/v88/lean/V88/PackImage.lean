import V88.PackTable

/-! Scale any integral array by a function of two indices only. -/
namespace V88.Pack
open Finset
noncomputable section

variable {X Y S T : Type} [Fintype Y] [Fintype S]

theorem image (k h t : ℕ) (hk : 0 < k) (hm : Fintype.card Y ≤ Fintype.card S*t)
    (M : X → Y → ℝ) (hM : ∀ i j, |M i j| ≤ 1) (x : T → X) (y : T → Y)
    (R : T → ℤ) (hR : ∀ i, |(R i:ℝ)| ≤ 2^h) :
    ∃ (a : S → X → ℝ) (b : S → Y → ℝ),
      (∀ s i, Height (space k h t) (a s i)) ∧ (∀ s j, Height (space k h t) (b s j)) ∧
      ∀ i, ∃ (z : ℤ) (e : ℝ), |e| ≤ 1/2^k ∧
        M (x i) (y i) * R i = (∑ s, a s (x i) * b s (y i) * R i) + 2^k*z + e := by
  obtain ⟨a,b,ha,hb,hr⟩ := table k h t hk hm M hM
  refine ⟨a,b,ha,hb,fun i => ?_⟩
  obtain ⟨z,e,he,hu⟩ := hr (x i) (y i)
  refine ⟨z * R i,e * R i,?_,?_⟩
  · rw [abs_mul]
    apply (mul_le_mul he (hR i) (abs_nonneg _) (by positivity)).trans_eq
    rw [pow_add]
    field_simp
  · rw [hu,← Finset.sum_mul,Int.cast_mul]
    ring

end
end V88.Pack
