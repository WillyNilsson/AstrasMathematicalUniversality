import V88.UnitSquare
import V88.FirstPrice

/-! The numerical price implication, assuming the finite test on each
close even approximation. No existence of a modular geometry is assumed here. -/
namespace V88.UnitRow
open Real ReverseCut
noncomputable section

def valid (v : ℝ) (s : ℝ) (d W : ℝ) : Prop :=
  ∃ a p : Fin 3 → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i, 0 ≤ p i) ∧ survives a p ∧
    a 0 ≤ v ∧ a 1 = s ∧ p 0 ≤ exp (-d/W) ∧ p 1 ≤ 1

theorem limit {v s d W B : ℝ} (h : valid v s d W) (hw : 0 < W)
    (pb : 0 < B) (bounded : exp (-B)*v ≤ 1/6) (near : s < 2/3) :
    d ≤ W*(1 + log (12*B)) := by
  obtain ⟨a,p,ha,hp,hs,hv,rfl,h1,h2⟩ := h
  have sm : exp (-B)*a 0 ≤ (1-a 1)/2 := by
    linarith [mul_le_mul_of_nonneg_left hv (exp_pos (-B)).le]
  have x := relative ha hp hs pb (by linarith) sm h2
  have lo : (12*B)⁻¹ ≤ (1-a 1)/(4*B) := by
    rw [← one_div]
    field_simp
    linarith
  have up := loss hw (by positivity) (lo.trans
    (x.trans (mul_le_mul_of_nonneg_left h1 (exp_pos _).le)))
  rw [Real.log_inv,sub_neg_eq_add] at up
  exact up

theorem explicit (x : ℝ) :
    0 < log (12 * max 1 x) ∧ exp (-log (12 * max 1 x)) * (2*x) ≤ 1/6 := by
  have one : 1 ≤ max 1 x := le_max_left _ _
  have pos : 0 < 12*max 1 x := by linarith
  refine ⟨Real.log_pos (by linarith),?_⟩
  rw [exp_neg,exp_log pos,inv_mul_le_iff₀ pos]
  linarith [le_max_right (1:ℝ) x]

theorem detect (A : Type) [DecidableEq A] [Fintype A] [Nonempty A] (u : Four A → ℤ)
    {d W : ℝ} (hw : 0 < W)
    (h : ∀ (c : ℚ) (z : Four A → ℤ), 0 ≤ (c:ℝ) → (c:ℝ) ≤ 1 →
      let q := (Fintype.card A:ℝ)
      let s := ‖vec (cross A) - (2:ℝ) • ((c:ℝ) • vec u + vec z)‖ / q
      s < 2/3 → valid (2*(‖vec u‖ / q)) s d W)
    (gap : W*(1+log (12*log (12*max 1 (‖vec u‖ / (Fintype.card A:ℝ))))) < d) :
    ∃ b : Four A → ℤ, ‖vec b‖ ≤ 128*(Fintype.card A:ℝ)^23 ∧ b ⬝ᵥ u = 0 ∧
      b ⬝ᵥ cross A = 1 := by
  rcases V88.UnitRow.square A u with small|⟨c,z,lo,hi,near⟩
  · exact small
  have q : 0 < (Fintype.card A:ℝ) := by positivity
  have s := (div_lt_iff₀ q).mpr (show
    ‖vec (cross A) - (2:ℝ) • ((c:ℝ) • vec u + vec z)‖ < 2/3*(Fintype.card A:ℝ) by
      linarith)
  obtain ⟨p,m⟩ := explicit (‖vec u‖ / (Fintype.card A:ℝ))
  exact (gap.not_ge (limit (h c z lo hi s) hw p m s)).elim

end
end V88.UnitRow
