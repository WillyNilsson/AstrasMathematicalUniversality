import V88.AscentLine

/-! Fractional part reduction followed by one scalar rational
approximation, with a bound independent of the array height. -/
namespace V88.Ascent
open Finset
noncomputable section

variable {X : Type} [Fintype X]

theorem near_unit {b δ : ℝ} (hb : 0 ≤ b) (hb' : b < 1) (pos : 0 < δ) :
    ∃ c : ℚ, 0 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1 ∧ |b-c| < δ := by
  obtain ⟨c,lo,hi⟩ := exists_rat_btwn (lt_min hb' (show b < b+δ by linarith))
  exact ⟨c,hb.trans lo.le,(lt_min_iff.mp hi).1.le,
    by rw [abs_of_neg (sub_neg.mpr lo)]; linarith [(lt_min_iff.mp hi).2]⟩

theorem close_rat (u D : X → ℤ) {R t ε : ℝ} (pos : 0 < R)
    (test : ∀ h : X → ℤ, (∀ i, |(h i : ℝ)| ≤ R) → h ⬝ᵥ u = 0 →
      integral (t * ((h ⬝ᵥ D : ℤ) : ℝ))) (gap : (Fintype.card X : ℝ)^3/R < ε) :
    ∃ (c : ℚ) (z : X → ℤ), 0 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1 ∧
      ∀ i, |t*D i - ((c:ℝ)*u i+z i)| < ε := by
  obtain ⟨b,z,hb,hb',hz⟩ := close_real u D pos test
  let M := (∑ i, |(u i:ℝ)|)+1
  have pm : 0 < M := by unfold M; positivity
  obtain ⟨c,pc,uc,near⟩ := near_unit hb hb' (div_pos (sub_pos.mpr gap) pm)
  refine ⟨c,z,pc,uc,fun i => ?_⟩
  have val := (lt_div_iff₀ pm).mp near
  have bound : |(u i:ℝ)| ≤ M := (single_le_sum (f := fun j => |(u j:ℝ)|)
    (fun j _ => abs_nonneg _) (mem_univ i)).trans (by unfold M; linarith)
  rw [show t*D i - ((c:ℝ)*u i+z i) =
    (t*D i - (b*u i+z i))+(b-c)*u i by ring]
  refine (abs_add_le ..).trans_lt ?_
  rw [abs_mul]
  have lt := (mul_le_mul_of_nonneg_left bound (abs_nonneg (b-(c:ℝ)))).trans_lt val
  linarith [hz i]

theorem odd_or_half (u D : X → ℤ) {R ε : ℝ} (pos : 0 < R)
    (gap : (Fintype.card X : ℝ)^3/R < ε) :
    (∃ h : X → ℤ, (∀ i, |(h i : ℝ)| ≤ R) ∧ h ⬝ᵥ u = 0 ∧ ¬ 2 ∣ h ⬝ᵥ D) ∨
    (∃ (c : ℚ) (z : X → ℤ), 0 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1 ∧
      ∀ i, |(D i:ℝ)/2 - ((c:ℝ)*u i+z i)| < ε) := by
  by_cases yes : ∃ h : X → ℤ, (∀ i, |(h i : ℝ)| ≤ R) ∧ h ⬝ᵥ u = 0 ∧ ¬ 2 ∣ h ⬝ᵥ D
  · exact Or.inl yes
  push Not at yes
  have test (h : X → ℤ) (le : ∀ i, |(h i : ℝ)| ≤ R) (zero : h ⬝ᵥ u = 0) :
      integral (2⁻¹ * ((h ⬝ᵥ D : ℤ):ℝ)) := by
    obtain ⟨k,hk⟩ := yes h le zero
    exact ⟨k,by rw [hk]; push_cast; simp⟩
  right
  simpa only [one_div, inv_mul_eq_div] using close_rat u D pos test gap

end
end V88.Ascent
