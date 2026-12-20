module

public import Astra.RecipeRate

/-!
# A finite obstruction at ten percent

An efficient small subrecipe of ideal width less than 1024 cannot
have width below its ideal. Indeed the only projections able to save
width use a strict shrink of a size of at least 21, followed by a
degree of at least two. This yields a sharper invariant than the
general logarithmic argument at this tolerance.
-/
@[expose] public section

namespace Astra.Recipe
open Real
noncomputable section

variable {w t a v u b q s n : ℕ}

def allowance := log ((104881:ℝ)/100000)
def margin := log ((32:ℝ)/31)

theorem allowanceIff (wp : 0 < w) (tp : 0 < t) :
    cost w t ≤ allowance ↔ 100000*w ≤ 104881*t := by
  rw [cost_ratio tp wp,allowance,log_le_log_iff (by positivity) (by norm_num),
    div_le_div_iff₀ (by positivity) (by norm_num),mul_comm (w:ℝ)]
  norm_cast

theorem margin_nn : 0 ≤ margin := log_nonneg (by norm_num)

theorem allowance_small : allowance ≤ 2*margin := by
  unfold allowance margin
  rw [←Nat.cast_ofNat (n:=2),←log_pow,log_le_log_iff (by norm_num) (by norm_num)]
  norm_num

theorem Builds.smallWidth (p : Builds w t a) (small : a < 10)
    (budget : cost w t ≤ allowance) : 2^a ≤ w := by
  induction p with
  | seed size => exact size
  | @product w t a v u b left right ih jh =>
    have x := cost_nonneg left.bounds.1 left.bounds.2.1
    have y := cost_nonneg right.bounds.1 right.bounds.2.1
    rw [cost_product left right] at budget
    rw [pow_add]
    exact Nat.mul_le_mul (ih (by omega) (by linarith)) (jh (by omega) (by linarith))
  | @project w t a q s v prev pos shrink sp width ih =>
    obtain ⟨tp,wt,ta⟩ := prev.bounds
    have wp := tp.trans_le wt
    have cap := (cost_project wp pos width).trans budget
    have sm : a < 10 := (Nat.le_mul_of_pos_right _ sp).trans_lt small
    have h := ih sm ((shrinkCost prev pos shrink).1.trans cap)
    by_cases one : s=1
    · rw [one,mul_one]
      rw [one,pow_one] at width
      exact h.trans (Nat.le_of_mul_le_mul_right width pos)
    have mid : a ≤ 4 := by
      have low := Nat.mul_le_mul_left a (show 2 ≤ s by omega)
      omega
    have dx : 2^a ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) mid
    have bd := (allowanceIff wp pos).mp cap
    have eq : 2^a=q := by omega
    rw [pow_mul,eq]
    exact (prev.project pos shrink sp width).bounds.2.1

theorem smallShrink (tp : 0 < q) (qt : q < t) (ta : t ≤ 2^a)
    (narrow : 2^a ≤ w) (cap : cost w q ≤ allowance) :
    5 ≤ a ∧ (a ≤ 6 → loss q a ≤ margin) := by
  have b := (allowanceIff (tp.trans (qt.trans_le (ta.trans narrow))) tp).mp cap
  constructor
  · by_contra! h
    have dx : 2^a ≤ 16 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : a ≤ 4)
    omega
  · intro h
    have r : 31*2^a ≤ 32*q := by
      interval_cases a <;> norm_num at b ta narrow ⊢ <;> omega
    unfold loss margin
    rw [←log_pow,←log_div (by positivity) (by positivity),log_le_log_iff
      (by positivity) (by norm_num),div_le_div_iff₀ (by positivity) (by norm_num),
      mul_comm _ (31:ℝ)]
    exact_mod_cast r

theorem earlyTen : Early 10 margin allowance := by
  intro w t a q p pos lt cap small
  have sm : a < 10 := by exact_mod_cast small
  have f := (shrinkCost p pos lt.le).1.trans cap
  have h := p.smallWidth sm f
  obtain ⟨five,smallLoss⟩ := smallShrink pos lt p.bounds.2.2 h cap
  have d : loss q a ≤ cost w q := by
    unfold loss cost
    rw [←log_pow]
    exact sub_le_sub (log_le_log (by positivity) (by exact_mod_cast h)) le_rfl
  have m := margin_nn
  have nonneg := cost_nonneg pos (lt.le.trans p.bounds.2.1)
  by_cases a6 : a ≤ 6
  · have g : (5:ℝ) ≤ a := by exact_mod_cast five
    linarith only [mul_le_mul_of_nonneg_right g (add_nonneg nonneg m),d,smallLoss a6]
  have g : (7:ℝ) ≤ a := by exact_mod_cast (show 7 ≤ a by omega)
  linarith only [mul_le_mul_of_nonneg_right g (add_nonneg nonneg m),d,cap,allowance_small,m]

theorem Builds.tenInvariant (p : Builds w t a) (budget : cost w t ≤ allowance) :
    10*loss t a ≤ (a:ℝ)*(cost w t + margin) :=
  p.invariant earlyTen margin_nn budget

end
end Astra.Recipe
