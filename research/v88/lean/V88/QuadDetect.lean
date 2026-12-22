import V88.QuadScale
import V88.AscentIdeal

/-! No small integral linear form killing the constructed vector
can detect the crossing. This uses all embeddings at once. -/
namespace V88.GridPrice
open NumberField Real Ascent
open scoped NumberField.House
noncomputable section

variable {X L : Type} [Fintype X] [Field L] [NumberField L]

theorem detect {t s α A N : ℝ} (pt : 0 < t) (ps : 0 < s) (pa : 0 < α)
    (wide : 12/(s*α)*t ≤ A) (cells : α*A ≤ N)
    (size : (Fintype.card X:ℝ) ≤ exp (4*t))
    {J : Ideal (𝓞 L)} (gap : ∀ z ∈ J, z ≠ 0 → exp (s*N) ≤ ‖z‖)
    {u D G : X → 𝓞 L} {E : X → L} {c : L} (ne : c ≠ 0)
    (eq : ∀ x, (u x:L) = c*((D x:L)-G x-E x))
    (goal : ∀ x, ‖D x‖ ≤ 1) (high : ∀ x, G x ∈ J)
    (low : ∀ x, house (E x) ≤ exp (2*t-s*N)) :
    sees (exp (s*α/3*A)) u D := by
  rw [div_mul_eq_mul_div] at wide
  have m := (div_le_iff₀ (mul_pos ps pa)).mp wide
  have b := mul_le_mul_of_nonneg_left cells ps.le
  refine ideal (exp_pos _).le ?_ ?_ ne eq goal high low
  · intro z hz zne
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right size (by positivity)) ?_
    apply lt_of_lt_of_le _ (gap z hz zne)
    rw [mul_one,← exp_add,exp_lt_exp]
    linarith only [m,b,pt]
  · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right size (by positivity)) ?_
    rw [← exp_add,← exp_add,exp_lt_one_iff]
    linarith only [m,b,pt]

end
end V88.GridPrice
