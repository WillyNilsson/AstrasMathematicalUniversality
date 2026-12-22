import V88.WireSquare

/-! A scale-free obstruction with an explicit one-cell rounding term. -/
namespace V88.Shift
open Finset
noncomputable section

theorem bend_bound {r R s g : ℝ} {m : ℕ} (hs : 0 ≤ s)
    (hr : 0 < r) (hR : 0 < R) (hg : g < 1) (hm : m*r ≤ g*R) :
    2*s*r^2*((m:ℝ)^2-1)/(3*(R-m*r)) ≤ 2*s*g^2/(3*(1-g))*R := by
  have hp := sub_pos.mpr hg
  have x : (1-g)*R ≤ R-m*r := by linarith
  have h := mul_pos hp hR
  have y := h.trans_le x
  calc
    _ ≤ 2*s*((m:ℝ)*r)^2/(3*((1-g)*R)) := by
      apply div_le_div₀ (by positivity) _ (by positivity) (by linarith)
      linarith only [mul_nonneg hs (sq_nonneg r)]
    _ ≤ 2*s*(g*R)^2/(3*((1-g)*R)) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2)
          (by positivity)) (by positivity)
    _ = _ := by field_simp

variable {d : Cost} {s : ℝ}

theorem Cap.slope (h : Cap d s) {r R E g : ℝ} (hr : 0 < r)
    (hR : 0 < R) (he : 0 ≤ E) (hg : 0 ≤ g) (ht : g < 1)
    (hl : ∀ a, E ≤ loss d s r a) :
    (g*E/r - 2*s*g^2/(3*(1-g)))*R - E ≤ loss d s R (0,0) := by
  let m := ⌊g*R/r⌋₊
  have lo : (m:ℝ)*r ≤ g*R := (le_div_iff₀ hr).mp (Nat.floor_le (by positivity))
  have hi : g*R/r < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have x : g*E/r*R - E ≤ m*E := by
    have a := mul_le_mul_of_nonneg_right hi.le he
    simp only [div_eq_mul_inv] at a ⊢
    linarith only [a]
  have z : 0 ≤ 2*s*g^2/(3*(1-g))*R := by
    have := h.mass
    have := sub_pos.mpr ht
    positivity
  rcases Nat.eq_zero_or_pos m with hz|pos
  · rw [hz,Nat.cast_zero] at x
    linarith only [x,z,h.zero_le hR.le (0,0)]
  have t := lo.trans_lt (mul_lt_of_lt_one_left hR ht)
  have f := h.floorCost (E := E) pos t fun _ _ _ _ => hl _
  linarith only [x,f,bend_bound h.mass hr hR ht lo]

end
end V88.Shift
