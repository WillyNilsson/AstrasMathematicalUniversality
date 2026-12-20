module

public import Astra.SmallRecipe

/-!
# An explicit length the dyadic recipe cannot certify

No nominal exact or ball estimate from this model can reach a ten
percent excess at 269 · 2^72. The lower bound is for this method
only. Read alongside the unconditional coding lower bound at 26 bits.
-/
@[expose] public section

namespace Astra.Recipe
open Real
noncomputable section

variable {w t a n : ℕ}

def testLength : ℕ := 269*2^72

theorem finiteGap : 81*(allowance+margin) < 10*log ((512:ℝ)/269) := by
  unfold allowance margin
  rw [←log_mul (by norm_num) (by norm_num),← Nat.cast_ofNat (n:=81),
    ← Nat.cast_ofNat (n:=10),←log_pow,←log_pow,
    log_lt_log_iff (by positivity) (by positivity)]
  norm_num

theorem allowedTen (tp : 0 < t) (np : 1000000 ≤ n) (price : exactPrice n t ≤ 11/10) :
    cost n t ≤ allowance := by
  have pos : 0 < n := by omega
  rw [allowanceIff pos tp]
  unfold exactPrice at price
  rw [div_le_div_iff₀ (by positivity) (by norm_num)] at price
  have large : (1000000:ℝ) ≤ n := by exact_mod_cast np
  have sq : (100000*(n:ℝ))^2 ≤ (104881*(t:ℝ))^2 := by
    linarith only [mul_le_mul_of_nonneg_right large (Nat.cast_nonneg (α:=ℝ) n),
      price,sq_nonneg (n:ℝ)]
  have l : 100000*(n:ℝ) ≤ 104881*(t:ℝ) := le_of_sq_le_sq sq (by positivity)
  exact_mod_cast l

theorem largeLoss (small : t ≤ testLength) (tp : 0 < t) (bits : 81 ≤ a) :
    (a:ℝ)*log ((512:ℝ)/269) ≤ 81 * loss t a := by
  have wide : log ((512:ℝ)/269) = 81*log 2 - log (testLength:ℝ) := by
    have e : (512:ℝ)/269 = (2:ℝ)^81/testLength := by unfold testLength;norm_num
    rw [e,log_div (by positivity) (by unfold testLength;positivity),log_pow]
    norm_num
  have h := log_le_log (show (0:ℝ)<t by positivity)
    (show (t:ℝ) ≤ testLength by exact_mod_cast small)
  have f : (81:ℝ) ≤ a := by exact_mod_cast bits
  rw [wide,loss]
  linarith only [mul_le_mul_of_nonneg_right f (log_natCast_nonneg testLength),h]

theorem Builds.finiteObstruction (p : Builds w t a) (fit : w ≤ testLength) :
    11/10 < exactPrice testLength t ∧ 11/10 < ballPrice testLength t := by
  have tp := p.bounds.1
  have lower : 11/10 < exactPrice testLength t := by
    by_contra! h
    have cap := allowedTen tp (by unfold testLength;decide) h
    have wt := p.bounds.2.1
    have f := (cost_mono (tp.trans_le wt) fit t).trans cap
    have bits : 81 ≤ a := by
      by_contra! small
      have low := (allowanceIff (by unfold testLength;decide) tp).mp cap
      have bound : t ≤ 2^80 := p.bounds.2.2.trans
        (Nat.pow_le_pow_right (by decide : 0<2) (by omega))
      unfold testLength at low
      omega
    have dx := largeLoss (wt.trans fit) tp bits
    have up := p.tenInvariant f
    have pos : 0 < (a:ℝ) := Nat.cast_pos.mpr (by omega)
    linarith only [dx,up,mul_lt_mul_of_pos_left finiteGap pos,mul_le_mul_of_nonneg_left f pos.le]
  exact ⟨lower,lower.trans_le (comparePrice _ _)⟩

theorem methodCutoff (N : ℕ) (avail : ∀ n ≥ N, ∃ w t a, Builds w t a ∧ w ≤ n ∧
    (exactPrice n t ≤ 11/10 ∨ ballPrice n t ≤ 11/10)) : 269*2^72 < N := by
  by_contra! h
  obtain ⟨w,t,a,p,fit,price⟩ := avail testLength h
  have bad := p.finiteObstruction fit
  exact price.elim bad.1.not_ge bad.2.not_ge

end
end Astra.Recipe
