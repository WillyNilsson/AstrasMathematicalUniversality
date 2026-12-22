import V88.QuadLength

/-! A uniform choice on a whole interval of log-heights. -/
namespace V88.GridPrice
open Tile
noncomputable section

theorem scales {u H : ℝ} (pu : 0 < u) (ph : 0 < H) (J : ℕ) (pj : 0 < J) :
    ∃ α C : ℝ, 0 < α ∧ 0 < C ∧ ∀ t A : ℝ, 0 < t → C*t ≤ A → A ≤ t^2 →
      ∃ k L : ℕ, J ≤ L ∧ t ≤ (2:ℝ)^k*L*u ∧
        (2:ℝ)^k*L*u ≤ (1+1/(J:ℝ))*t ∧
        α*A ≤ ((2:ℝ)^k)^2*L ∧ H*(((2:ℝ)^k)^2*L) ≤ A := by
  let K := (J:ℝ)+4*H/u^2
  have one : (1:ℝ) ≤ J := by exact_mod_cast pj
  have jk : (J:ℝ) ≤ K := le_add_of_nonneg_right (by positivity)
  have kp := one.trans jk
  have pos : 0 < K := lt_of_lt_of_le one_pos kp
  refine ⟨1/(4*K*u^2),2*K*u,by positivity,by positivity,?_⟩
  intro t A pt lo hi
  obtain ⟨B,hb,bt,h1,h2⟩ := pick pu pt kp lo hi
  have j : J ≤ B := by exact_mod_cast jk.trans hb
  obtain ⟨k,L,b,l,_,t1,t2⟩ := cover B (pj.trans_le j) pu bt
  have z : 1/(B:ℝ) ≤ 1/(J:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast j)
  have t3 := t2.trans (mul_le_mul_of_nonneg_right (add_le_add_right z 1) pt.le)
  have t4 : (2:ℝ)^k*L*u ≤ 2*t := by
    refine t3.trans (mul_le_mul_of_nonneg_right ?_ pt.le)
    linarith [one_div_le_one_div_of_le (by norm_num) one]
  obtain ⟨x,y⟩ := volume pu pt b l t1 t4
  let N := ((2:ℝ)^k)^2*L
  have np : 0 ≤ N := by unfold N; positivity
  have pb : (0:ℝ) < B := pos.trans_le hb
  refine ⟨k,L,j.trans b,t1,t3,?_,?_⟩
  · rw [div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ (by positivity)).mpr
    apply (mul_le_mul_iff_right₀ pb).mp
    linarith only [h2,mul_le_mul_of_nonneg_left x pos.le]
  · have h : 4*H ≤ K*u^2 := by
      exact (div_le_iff₀ (by positivity)).mp
        (show 4*H/u^2 ≤ K from le_add_of_nonneg_left (by positivity))
    apply (mul_le_mul_iff_right₀ pb).mp
    linarith only [h1,mul_le_mul_of_nonneg_left h (show 0 ≤ B*N by positivity),
      mul_le_mul_of_nonneg_left y pos.le]

end
end V88.GridPrice
