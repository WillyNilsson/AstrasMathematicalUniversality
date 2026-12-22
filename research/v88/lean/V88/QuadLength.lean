import V88.QuadEdge

/-! Side length and number of occurrences for a prescribed height
budget, between a sufficiently large linear and the quadratic scale. -/
namespace V88.GridPrice
open Finset Tile Real
noncomputable section

theorem volume {u t : ℝ} {L B k : ℕ} (pu : 0 < u) (pt : 0 < t)
    (bl : B ≤ L) (lb : L ≤ 2*B) (low : t ≤ (2:ℝ)^k*L*u)
    (high : (2:ℝ)^k*L*u ≤ 2*t) :
    t^2 ≤ 2*B*u^2*(((2:ℝ)^k)^2*L) ∧ B*u^2*(((2:ℝ)^k)^2*L) ≤ 4*t^2 := by
  have n : 0 ≤ u^2*(((2:ℝ)^k)^2*L) := by positivity
  have f : (B:ℝ) ≤ L := by exact_mod_cast bl
  have g : (L:ℝ) ≤ 2*B := by exact_mod_cast lb
  constructor
  · linarith only [pow_le_pow_left₀ pt.le low 2,mul_le_mul_of_nonneg_right g n]
  · linarith only [pow_le_pow_left₀ (by positivity) high 2,mul_le_mul_of_nonneg_right f n]

theorem pick {K u t A : ℝ} (pu : 0 < u) (pt : 0 < t)
    (pk : 1 ≤ K) (lo : 2*K*u*t ≤ A) (hi : A ≤ t^2) :
    ∃ B : ℕ, K ≤ (B:ℝ) ∧ B*u ≤ t ∧ K*t^2 ≤ B*A ∧ B*A ≤ 2*K*t^2 := by
  have pos : 0 < K := by linarith
  have pa : 0 < A := lt_of_lt_of_le (by positivity) lo
  let y := K*t^2/A
  have e : K ≤ y := (le_div_iff₀ pa).mpr (mul_le_mul_of_nonneg_left hi pos.le)
  let B := ⌈y⌉₊
  have lower : y ≤ B := Nat.le_ceil y
  have upper : (B:ℝ) ≤ 2*y := by
    have := Nat.ceil_lt_add_one (pos.le.trans e)
    unfold B
    linarith
  have f : (B:ℝ)*A ≤ 2*K*t^2 := by
    linarith only [mul_le_mul_of_nonneg_right upper pa.le,
      show y*A = K*t^2 from div_mul_cancel₀ _ pa.ne']
  refine ⟨B,e.trans lower,?_,(div_le_iff₀ pa).mp lower,f⟩
  apply (mul_le_mul_iff_left₀ pa).mp
  linarith only [mul_le_mul_of_nonneg_right f pu.le,mul_le_mul_of_nonneg_right lo pt.le]

end
end V88.GridPrice
