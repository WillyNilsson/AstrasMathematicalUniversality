import V88.GapPeak

/-! The size of the Jensen gap alone gives the centered call curve.
Here k is the power divided by the positive direct-sum width. -/
namespace V88.Gap
open MeasureTheory Filter Real
noncomputable section

theorem point (x : ℝ) :
    0 ≤ 2*soft x-x-|x| ∧ 2*soft x-x-|x| ≤ 2*log 2 := by
  obtain ⟨hl,hu⟩ := ceiling x
  rcases le_total 0 x with h|h
  · rw [max_eq_left h] at hl hu
    rw [abs_of_nonneg h]
    constructor <;> linarith
  rw [max_eq_right h] at hl hu
  rw [abs_of_nonpos h]
  constructor <;> linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → ℝ}

theorem averaged (hx : Integrable X μ) (hs : Integrable (fun w => soft (X w)) μ) :
    let a := 2*(∫ w, soft (X w) ∂μ)-(∫ w, X w ∂μ)-(∫ w, |X w| ∂μ)
    0 ≤ a ∧ a ≤ 2*log 2 := by
  let f := fun w => 2*soft (X w)-X w-|X w|
  have h : Integrable (fun w => 2*soft (X w)-X w) μ := (hs.const_mul 2).sub hx
  have hf : Integrable f μ := h.sub hx.abs
  have a := integral_mono (integrable_const 0) hf (fun w => (point (X w)).1)
  have b := integral_mono hf (integrable_const (2*log 2)) (fun w => (point (X w)).2)
  have eq : (∫ w, f w ∂μ) = 2*(∫ w, soft (X w) ∂μ)-(∫ w, X w ∂μ)-(∫ w, |X w| ∂μ) := by
    unfold f
    rw [integral_sub h hx.abs,integral_sub (hs.const_mul _) hx,integral_const_mul]
  rw [integral_const,probReal_univ,one_smul,eq] at a b
  exact ⟨a,b⟩

theorem observed (hx : Integrable X μ) {k : ℝ} (hk : 0 < k) (t : ℝ)
    (hs : Integrable (fun w => soft (k*(X w-t))) μ) :
    let j := (∫ w, soft (k*(X w-t)) ∂μ)-soft (k*((∫ w, X w ∂μ)-t))
    |j/k - curve μ X t| ≤ log 2 / k := by
  have hi : Integrable (fun w => X w-t) μ := hx.sub (integrable_const t)
  have e := averaged (hi.const_mul k) hs
  have ax : (∫ w, k*(X w-t) ∂μ) = k*((∫ w, X w ∂μ)-t) := by
    rw [integral_const_mul,integral_sub hx (integrable_const t)]
    simp
  have ae : (∫ w, |k*(X w-t)| ∂μ) = k*(∫ w, |X w-t| ∂μ) := by
    simp_rw [abs_mul,abs_of_pos hk]
    exact integral_const_mul k _
  dsimp only at e ⊢
  rw [ax,ae] at e
  have h := point (k*((∫ w, X w ∂μ)-t))
  rw [abs_mul,abs_of_pos hk] at h
  unfold curve
  rw [abs_le]
  constructor
  · field_simp
    linarith
  · field_simp
    linarith

end
end V88.Gap
