import V88.UnitEuclid

/-! Approximate the real scalar, and transfer from a nearby
fractional phase to the half-crossing. -/
namespace V88.UnitRow
open Finset Ascent
noncomputable section

variable {X : Type} [Fintype X]

theorem rat [Nonempty X] (u D : X → ℤ) {R t ε : ℝ} (pos : 0 < R)
    (test : ∀ h : X → ℤ, ‖vec h‖ ≤ R → h ⬝ᵥ u = 0 →
      integral (t * ((h ⬝ᵥ D : ℤ):ℝ))) (gap : (Fintype.card X : ℝ)^3/R < ε) :
    ∃ c : ℚ, ∃ z : X → ℤ, 0 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1 ∧
      ‖t • vec D - ((c:ℝ) • vec u + vec z)‖ < ε := by
  obtain ⟨a,z,pa,ha,near⟩ := approx u D pos test
  obtain ⟨c,pc,hc,diff⟩ := near_unit pa ha
    (div_pos (sub_pos.mpr gap) (show 0 < ‖vec u‖+1 by positivity))
  refine ⟨c,z,pc,hc,?_⟩
  have sm : |a-(c:ℝ)| * ‖vec u‖ < ε-(Fintype.card X : ℝ)^3/R := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (show ‖vec u‖ ≤ ‖vec u‖+1 by linarith) (abs_nonneg _)) ?_
    exact (lt_div_iff₀ (by positivity)).mp diff
  rw [show t • vec D - ((c:ℝ) • vec u + vec z) =
    (t • vec D - (a • vec u + vec z)) + (a-(c:ℝ)) • vec u by rw [sub_smul]; abel]
  refine (norm_add_le ..).trans_lt ?_
  rw [norm_smul,Real.norm_eq_abs]
  linarith

theorem phase {p : ℕ} (hp : 2 ≤ p) :
    ∃ t : ℝ, |1-2*t| ≤ 1/3 ∧ ∀ z : ℤ, (p:ℤ) ∣ z → integral (t*(z:ℝ)) := by
  let k := p/2
  have pm : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  refine ⟨(k:ℝ)/p,?_,?_⟩
  · have l : (2:ℝ)*k ≤ p := by exact_mod_cast (show 2*k ≤ p by unfold k; omega)
    have h : (p:ℝ) ≤ 3*k := by exact_mod_cast (show p ≤ 3*k by unfold k; omega)
    rw [← mul_div_assoc,abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ pm).mpr (by simpa)))]
    field_simp
    linarith
  · rintro z ⟨y,rfl⟩
    refine ⟨(k:ℤ)*y,?_⟩
    dsimp only
    rw [zsmul_eq_mul]
    push_cast
    field_simp

theorem half {t q : ℝ} {D : X → ℤ} {v : EuclideanSpace ℝ X}
    (phase_bd : |1-2*t| ≤ 1/3) (hd : ‖vec D‖ = q)
    (near : ‖t • vec D - v‖ < q/6) :
    ‖vec D - (2:ℝ) • v‖ < 2*q/3 := by
  rw [show vec D - (2:ℝ) • v = (1-2*t) • vec D + (2:ℝ) • (t • vec D-v) by
    rw [sub_smul,one_smul,smul_sub,smul_smul]; abel]
  refine (norm_add_le ..).trans_lt ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs, Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have l := mul_le_mul_of_nonneg_right phase_bd (norm_nonneg (vec D))
  rw [hd] at l ⊢
  linarith

end
end V88.UnitRow
