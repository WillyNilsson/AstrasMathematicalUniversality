import V88.QuadScale

/-! A fixed leaf size pays for the tree and for projection to the
desired alphabet. -/
namespace V88.GridPrice
open Real
noncomputable section

theorem cheap {x : ℝ} (one : 1 ≤ x) : log (x+1) ≤ 4*√x := by
  have pos : 0 < x := by linarith
  have e := sq_sqrt pos.le
  have t := log_le_log (show 0 < x+1 by positivity)
    (show x+1 ≤ (2*√x)^2 by linarith)
  rw [Real.log_pow] at t
  push_cast at t
  linarith [log_le_sub_one_of_pos (show 0 < 2*√x by positivity)]

theorem pay {η x : ℝ} (pos : 0 < η) (one : 1 ≤ x) (wide : (416/η)^2 ≤ x) :
    104*log (x+1) ≤ η*x := by
  have le : 416/η ≤ √x := by
    refine le_of_sq_le_sq ?_ (sqrt_nonneg _)
    rwa [sq_sqrt (by linarith)]
  have t := mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mp le) (sqrt_nonneg x)
  linarith only [cheap one,t,congrArg (fun z => η*z) (sq_sqrt (show 0 ≤ x by linarith))]

theorem threshold {u x D s δ : ℝ} (stress : x*u < D*s) (discount : 0 < δ) :
    ∃ J : ℕ, 0 < J ∧ 4/J ≤ δ/2 ∧
      ∀ L : ℕ, J ≤ L → x*L*u+104*log (L+1:ℝ) ≤ D*s*L := by
  have pos := sub_pos.mpr stress
  obtain ⟨J,hj⟩ := exists_nat_gt (max (8/δ) ((416/(D*s-x*u))^2))
  obtain ⟨a,b⟩ := max_lt_iff.mp hj
  have jp : (0:ℝ) < J := lt_trans (by positivity) a
  refine ⟨J,by exact_mod_cast jp,?_,?_⟩
  · apply (div_le_iff₀ jp).mpr
    linarith only [(div_lt_iff₀ discount).mp a]
  · intro L hl
    have le : (J:ℝ) ≤ L := by exact_mod_cast hl
    have e : (1:ℝ) ≤ J := by exact_mod_cast (show 1 ≤ J from by exact_mod_cast jp)
    linarith only [pay pos (e.trans le) (b.le.trans le)]

end
end V88.GridPrice
