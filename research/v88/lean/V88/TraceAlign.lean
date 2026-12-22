import V88.RayRound

/-! A finite choice forced by integer product comparisons and one
exponential mass equality. The scale may vary between coordinates. -/
namespace V88.TraceLoss
open Finset Real
noncomputable section

variable {ι Γ : Type*} [Fintype ι] [Fintype Γ] [Nonempty Γ]

theorem tangent (x y : ℝ) :
    exp x * (y - x + 1) ≤ exp y := by
  simpa [← exp_add] using mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le

theorem strict_tangent {x y : ℝ} (h : x ≠ y) :
    exp x * (y - x + 1) < exp y := by
  simpa [← exp_add] using mul_lt_mul_of_pos_left (add_one_lt_exp (sub_ne_zero.mpr h.symm))
    (exp_pos x)

theorem aligned {u : ι → ℝ} {v : Γ → ι → ℝ} {a : ι → ℝ}
    (scale : ∀ i, 0 < a i)
    (mass : ∀ g, (∑ i, exp (a i*v g i)) ≤ ∑ i, exp (a i*u i))
    (products : ∀ m : ι → ℕ, ∃ g, (∑ i, (m i:ℝ)*(u i-v g i)) ≤ 0) :
    ∃ g, ∀ i, u i = v g i := by
  classical
  by_contra! h
  let w (i : ι) := exp (a i*u i) * a i
  let d (i : ι) := ∑ g, |u i - v g i|
  let cost (g : Γ) := ∑ i, w i * (u i-v g i)
  obtain ⟨g,-,least⟩ := exists_min_image univ cost univ_nonempty
  have pos : 0 < cost g := by
    have low : (∑ i, exp (a i*u i) * (a i*v g i - a i*u i + 1)) < ∑ i, exp (a i*v g i) := by
      obtain ⟨i,hi⟩ := h g
      exact sum_lt_sum (fun i _ => tangent _ _)
        ⟨i,mem_univ _,strict_tangent (fun e => hi (mul_left_cancel₀ (scale i).ne' e))⟩
    have eq : cost g = (∑ i, exp (a i*u i)) -
        ∑ i, exp (a i*u i) * (a i*v g i - a i*u i + 1) := by
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by unfold w; ring
    rw [eq]
    exact sub_pos.mpr (low.trans_le (mass g))
  let A (p : ι → ℝ) := ∃ j, p = v j
  have cap : ∀ p, A p → ∀ i, -d i ≤ u i-p i := by
    rintro p ⟨j,rfl⟩ i
    exact (neg_le.mpr ((neg_le_abs _).trans
      (single_le_sum (f := fun t => |u i - v t i|) (fun _ _ => abs_nonneg _) (mem_univ j))))
  have test : ∀ m : ι → ℕ, ∃ p, A p ∧ (∑ i, (m i:ℝ)*(u i-p i)) ≤ 0 := by
    intro m
    obtain ⟨j,hj⟩ := products m
    exact ⟨v j,⟨j,rfl⟩,hj⟩
  obtain ⟨p,⟨j,rfl⟩,hj⟩ := V88.Stable.rounded cap
    (fun _ => sum_nonneg fun _ _ => abs_nonneg _) test w
    (fun i => (mul_pos (exp_pos _) (scale i)).le) _ pos
  exact hj.not_ge (least j (mem_univ _))

end
end V88.TraceLoss
