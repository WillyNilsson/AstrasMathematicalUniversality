import V88.TilePoly

/-! A node at height h spans sides of at most 2^ceil(h/2) cells.
The cumulative cost including the final sum is bounded per leaf. -/
namespace V88.Tile
noncomputable section

def fee (h : ℕ) : ℝ := 4*2^((h+1)/2)*(h+1 : ℝ)

def budget : ℕ → ℝ
  | 0 => 0
  | h+1 => 2 * budget h + fee (h+1)

theorem fee_nn (h : ℕ) : 0 ≤ fee h := by unfold fee; positivity

theorem budget_nn (h : ℕ) : 0 ≤ budget h := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    rw [budget]
    exact add_nonneg (by positivity) (fee_nn _)

theorem fee_even (k : ℕ) : fee (2*k) = 4*2^k*(2*k+1:ℝ) := by
  simp only [fee,show (2*k+1)/2 = k by omega,Nat.cast_mul,Nat.cast_ofNat]

theorem fee_odd (k : ℕ) : fee (2*k+1) = 8*2^k*(2*k+2:ℝ) := by
  simp only [fee,show (2*k+1+1)/2 = k+1 by omega,Nat.cast_mul,Nat.cast_ofNat,
    Nat.cast_add,Nat.cast_one,pow_succ]
  ring

theorem formula (k : ℕ) :
    budget (2*k) = 52*(2:ℝ)^(2*k) - (24*k+52:ℝ)*2^k := by
  induction k with
  | zero => norm_num [budget]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+1+1 by omega,budget,budget,ih,fee_odd,
      show 2*k+1+1=2*(k+1) by omega,fee_even]
    simp only [Nat.cast_succ,pow_mul,pow_succ]
    ring

theorem total (k : ℕ) : budget (2*k) + fee (2*k) ≤ 52*(2:ℝ)^(2*k) := by
  rw [formula,fee_even]
  linarith only [show 0 ≤ ((16:ℝ)*k+48)*2^k by positivity]

end
end V88.Tile
