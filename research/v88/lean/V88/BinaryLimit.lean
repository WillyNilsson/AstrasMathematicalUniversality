import V88.BinaryScale
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! Rounding the rational prime exponent and controlling theta on
every fixed bounded part of the price range. -/
namespace V88.Binary
open Real Filter Topology
noncomputable section

def offset (b h u a : ℝ) (n : ℕ) := (⌈(u+b*log n-h)/a⌉₊:ℝ)*a

theorem sufficient (b h u : ℝ) {a : ℝ} (pos : 0 < a) (n : ℕ) :
    u+b*log n ≤ h+offset b h u a n := by
  have hh := (div_le_iff₀ pos).mp (Nat.le_ceil ((u+b*log n-h)/a))
  unfold offset
  linarith

theorem rounded (b h u : ℝ) {a : ℝ} (pos : 0 < a) {n : ℕ} (le : h ≤ u+b*log n) :
    h+offset b h u a n ≤ u+b*log n+a := by
  have hh := Nat.ceil_lt_add_one (div_nonneg (sub_nonneg.mpr le) pos.le)
  have f := mul_lt_mul_of_pos_right hh pos
  rw [add_mul,div_mul_cancel₀ _ pos.ne',one_mul] at f
  unfold offset
  linarith

theorem theta_bound {b h c H u L a : ℝ} {n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (hu : H ≤ u) (hl : 0 ≤ L) (pa : 0 ≤ a)
    (lo : u+b*log n ≤ h+c) (hi : h+c ≤ u+b*log n+a) :
    exp (-(u-H+L+a)/b) ≤ theta b h c H L n ∧ theta b h c H L n ≤ 1 := by
  unfold theta
  constructor
  · have p : 0 ≤ (u-H+L+a)/b := div_nonneg (by linarith) hb.le
    have e : exp ((h+c-(H-L))/b) ≤ exp (log n+(u-H+L+a)/b) := by
      apply exp_le_exp.mpr
      field_simp
      linarith
    rw [exp_add,exp_log (by positivity)] at e
    rw [neg_div,exp_neg,le_div_iff₀ (denom_pos _ _ _ _),inv_mul_le_iff₀ (exp_pos _)]
    unfold scale denom
    linarith [one_le_exp p]
  rw [div_le_one (denom_pos _ _ _ _)]
  exact large hb hn (by linarith)

theorem tends_one {H u L a : ℝ} (hu : H ≤ u) (hl : 0 ≤ L) (pa : 0 < a)
    (b h : ℕ → ℝ) (wide : Tendsto b atTop atTop)
    (room : ∀ᶠ n in atTop, h n ≤ u+b n*log n) :
    Tendsto (fun n => theta (b n) (h n) (offset (b n) (h n) u a n) H L n) atTop (𝓝 1) := by
  have exp_lim : Tendsto (fun n => exp (-(u-H+L+a)/b n)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := -(u-H+L+a))).div_atTop wide).rexp
  have k : ∀ᶠ n : ℕ in atTop, exp (-(u-H+L+a)/b n) ≤
      theta (b n) (h n) (offset (b n) (h n) u a n) H L n ∧
      theta (b n) (h n) (offset (b n) (h n) u a n) H L n ≤ 1 := by
    filter_upwards [eventually_gt_atTop 0,wide.eventually (eventually_gt_atTop 0),room]
      with n hn hb le
    exact theta_bound hb hn hu hl pa.le (sufficient _ _ _ pa n) (rounded _ _ _ pa le)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' exp_lim tendsto_const_nhds
    (k.mono fun _ h => h.1) (k.mono fun _ h => h.2)

end
end V88.Binary
