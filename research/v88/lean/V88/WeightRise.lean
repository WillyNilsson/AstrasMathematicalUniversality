import V88.WeightExact

/-! Convexity at the larger radius proves monotonicity at fixed
leaf losses. Actual leaf losses can rise at different rates. -/
namespace V88.Stable
open V88.Stable.Tree
noncomputable section

variable {ι : Type*}

theorem increase (f d : ι → ℝ) (t : Tree ι) :
    Rising (fun r => dropAt f d r t) := by
  intro r R pr le
  have pR := pr.trans_le le
  have h := loss (f := shift f d R) (p := shift f d r)
    (d := fun i => (1/r-1/R)*d i)
    (fun i => by unfold shift; apply le_of_eq; ring) t
  rw [scale] at h
  have pos : 0 ≤ 1/r-1/R := sub_nonneg.mpr (one_div_le_one_div_of_le pr le)
  have e := h.trans (mul_le_mul_of_nonneg_left (lower f d pR t) pos)
  have u := mul_le_mul_of_nonneg_left e pr.le
  unfold dropAt at *
  rw [← mul_assoc,← mul_assoc,show r*(1/r-1/R)*R = R-r by field_simp] at u
  linarith

theorem branch_rising (f : ι → ℝ) (t : Tree ι) {d : ℝ → ι → ℝ}
    (inc : ∀ i, Rising (fun r => d r i)) :
    Rising (branch f t d) := by
  intro r R pr le
  exact (increase f (d r) t _ _ pr le).trans
    (drop_mono f (fun i => inc i _ _ pr le) (pr.trans_le le) t)

theorem weighted_rising (f : ι → ℝ) (t : Tree ι) {d : ℝ → ι → ℝ}
    (inc : ∀ i, Rising (fun r => d r i)) :
    Rising (weighted f t d) :=
  fun _ _ pr le => mono f (fun i => inc i _ _ pr le) t

end
end V88.Stable
