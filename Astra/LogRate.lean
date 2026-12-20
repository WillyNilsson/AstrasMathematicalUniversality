module

public import Astra.TargetRate

/-!
# Keeping the change-of-base logarithm

The sharper rate has denominator (r+1)^2 and argument log n / log log n.
Only lengths at least 16 occur in the final estimate.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Asymptotics
noncomputable section

def binaryLength (u : ℕ) := Nat.log 2 u + 1

variable {C d u r n : ℕ}

theorem betweenLog (cp : 1 ≤ C) (dp : 1 ≤ d) (large : 2^C ≤ n) :
    ∃ u : ℕ, 1 ≤ u ∧ 2^u ≤ n ∧ 2^(C*binaryLength u*u^d) ≤ n ∧
      n < 2^(C*binaryLength (u+1)*(u+1)^d) := by
  have self (x : ℕ) : x ≤ C*binaryLength x*x^d :=
    (Nat.le_self_pow (by omega : d ≠ 0) x).trans
      (Nat.le_mul_of_pos_left _ (by unfold binaryLength;positivity))
  have pos : ∃ t : ℕ, n < 2^(C*binaryLength t*t^d) :=
    ⟨n,Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) (self n))⟩
  let t := Nat.find pos
  have hi : n < 2^(C*binaryLength t*t^d) := Nat.find_spec pos
  have tp : 1 < t := by
    by_contra! h
    have le : t^d ≤ 1 := (Nat.pow_le_pow_left h d).trans_eq (one_pow _)
    have bl : binaryLength t = 1 := by interval_cases t <;> decide
    rw [bl,mul_one] at hi
    have b : C*t^d ≤ C := (Nat.mul_le_mul_left C le).trans_eq (mul_one _)
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) b).trans large)
  have lo : 2^(C*binaryLength (t-1)*(t-1)^d) ≤ n :=
    le_of_not_gt (Nat.find_min pos (show t-1 < t by omega))
  exact ⟨t-1,by omega,(Nat.pow_le_pow_right (by decide) (self _)).trans lo,lo,
    by rwa [Nat.sub_add_cancel tp.le]⟩

theorem logTwoBounds : (1:ℝ)/2 ≤ Real.log 2 ∧ Real.log 2 ≤ 1 := by
  have low := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at low
  constructor <;> linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem logLarge (large : 16 ≤ n) :
    2 ≤ Real.log n ∧ Real.log 2 ≤ Real.log (Real.log n) := by
  have h := Real.log_le_log (by norm_num : (0:ℝ) < 2^4)
    (show (2:ℝ)^4 ≤ n by exact_mod_cast large)
  rw [Real.log_pow] at h
  have lo : 2 ≤ Real.log n := by norm_num at h;linarith [logTwoBounds.1]
  exact ⟨lo,Real.log_le_log (by norm_num) lo⟩

theorem binaryLengthBound (large : 16 ≤ n) (lo : 2^u ≤ n) :
    (binaryLength (u+1) : ℝ) ≤ 8*Real.log (Real.log n) := by
  obtain ⟨h,h'⟩ := logLarge large
  have b := Real.log_le_log (by positivity : 0 < (2:ℝ)^u)
    (show (2:ℝ)^u ≤ n by exact_mod_cast lo)
  rw [Real.log_pow] at b
  have bu : (u:ℝ)+1 ≤ 4*Real.log n := by nlinarith [logTwoBounds.1,Nat.cast_nonneg (α:=ℝ) u]
  let j := Nat.log 2 (u+1)
  have low : (2:ℝ)^j ≤ (u:ℝ)+1 := by
    exact_mod_cast (dyadic (u+1) (by omega)).1
  have upper : (2:ℝ)^j ≤ 2^2*Real.log n := (low.trans bu).trans_eq (by ring)
  have a := Real.log_le_log (by positivity) upper
  rw [Real.log_mul (by positivity) (by linarith),Real.log_pow,Real.log_pow] at a
  change ((j+1:ℕ) : ℝ) ≤ _
  push_cast at a ⊢
  nlinarith [logTwoBounds.1,Nat.cast_nonneg (α:=ℝ) j]

theorem logLogScale (cp : 1 ≤ C) (dp : 1 ≤ d) (up : 1 ≤ u)
    (large : 16 ≤ n) (lo : 2^u ≤ n) (hi : n < 2^(C*binaryLength (u+1)*(u+1)^d)) :
    (Real.log n / Real.log (Real.log n)) ^ (d:ℝ)⁻¹ ≤ (16*C:ℝ)*u := by
  have u1 : (1:ℝ) ≤ u := by exact_mod_cast up
  have c1 : (1:ℝ) ≤ C := by exact_mod_cast cp
  have hp : 0 < Real.log n := by linarith [(logLarge large).1]
  have hpp : 0 < Real.log (Real.log n) := by linarith [(logLarge large).2,logTwoBounds.1]
  have pos := div_pos hp hpp
  have dn : d ≠ 0 := by omega
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg pos.le _) (by positivity) dn).mp
  rw [Real.rpow_inv_natCast_pow pos.le dn,div_le_iff₀ hpp]
  have lc := Real.log_le_log (by positivity : 0 < (n:ℝ))
    (show (n:ℝ) ≤ (2:ℝ)^(C*binaryLength (u+1)*(u+1)^d) by exact_mod_cast hi.le)
  rw [Real.log_pow] at lc
  have ub := binaryLengthBound large lo
  have hc : 8*(C:ℝ) ≤ (8*(C:ℝ))^d := le_self_pow₀ (by linarith) dn
  calc
    _ ≤ _ := lc
    _ ≤ (↑(C*binaryLength (u+1)*(u+1)^d) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left logTwoBounds.2 (by positivity)
    _ = (C:ℝ)*binaryLength (u+1)*((u:ℝ)+1)^d := by simp
    _ ≤ (C:ℝ)*(8*Real.log (Real.log n))*(2*(u:ℝ))^d :=
      mul_le_mul (mul_le_mul_of_nonneg_left ub (by positivity))
        (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    _ = 8*(C:ℝ)*(2*(u:ℝ))^d*Real.log (Real.log n) := by ring
    _ ≤ (8*(C:ℝ))^d*(2*(u:ℝ))^d*Real.log (Real.log n) := by gcongr
    _ = _ := by rw [←mul_pow];ring

theorem sharpRateOfEstimate (cp : 1 ≤ C) (dp : 1 ≤ d)
    (estimate : ∀ u, 1 ≤ u → ∀ n ≥ 2^(C*binaryLength u*u^d), HasEstimate r u n)
    {f : ℕ → ℝ} (which : f = exactDensity r ∨ f = ballDensity r) :
    (fun n => f n - 1) =O[atTop] (fun n : ℕ => (Real.log n / Real.log (Real.log n)) ^ (-(d:ℝ)⁻¹)) := by
  apply IsBigO.of_bound ((5:ℝ)^(2*r+1) * (16*C))
  filter_upwards [eventually_ge_atTop (2^C : ℕ),eventually_ge_atTop (16:ℕ)] with n large np
  obtain ⟨u,up,b,lo,hi⟩ := betweenLog cp dp large
  have bd := simultaneousOfEstimate up (estimate _ up _ lo)
  have hx : f n ∈ Set.Icc (1:ℝ) ((1+4/(u:ℝ))^(2*r+1)) :=
    which.elim (fun h => h.symm ▸ bd.1) (fun h => h.symm ▸ bd.2)
  have logp : 0 < Real.log n / Real.log (Real.log n) :=
    div_pos (by linarith [(logLarge np).1]) (by linarith [(logLarge np).2,logTwoBounds.1])
  have ls := logLogScale cp dp up np b hi
  have lp := Real.rpow_pos_of_pos logp (d:ℝ)⁻¹
  have cost := factorCost (2*r+1) (show (1:ℝ) ≤ u by exact_mod_cast up)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1),
    Real.rpow_neg logp.le,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr lp),←div_eq_mul_inv,
    le_div_iff₀ lp]
  calc
    _ ≤ (f n - 1) * (16*(C:ℝ)*u) := mul_le_mul_of_nonneg_left ls (sub_nonneg.mpr hx.1)
    _ = ((f n - 1)*u) * (16*(C:ℝ)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 1) (Nat.cast_nonneg u))
      linarith
theorem sharpSaving (rp : 2 ≤ r) {f : ℕ → ℝ}
    (which : f = exactDensity r ∨ f = ballDensity r) :
    (fun n => f n - 1) =O[atTop]
      (fun n : ℕ => (Real.log n / Real.log (Real.log n)) ^ (-(((r+1)^2:ℕ):ℝ)⁻¹)) := by
  have cp : 1 ≤ targetCoeff r := by unfold targetCoeff scaleCoeff;omega
  have dp : 1 ≤ (r+1)^2 := by nlinarith
  apply sharpRateOfEstimate cp dp _ which
  intro u up n hn
  have t : 1 ≤ binaryLength u := by unfold binaryLength;omega
  have log : u ≤ 2^binaryLength u := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) u).le
  exact targetBound rp up n ((targetGrowthLog rp up t log).trans hn)

theorem exactSharpRate (r : ℕ) (rp : 2 ≤ r) :
    (fun n => exactDensity r n - 1) =O[atTop]
      (fun n : ℕ => (Real.log n / Real.log (Real.log n)) ^ (-(((r+1)^2:ℕ):ℝ)⁻¹)) :=
  sharpSaving rp (Or.inl rfl)

theorem ballSharpRate (r : ℕ) (rp : 2 ≤ r) :
    (fun n => ballDensity r n - 1) =O[atTop]
      (fun n : ℕ => (Real.log n / Real.log (Real.log n)) ^ (-(((r+1)^2:ℕ):ℝ)⁻¹)) :=
  sharpSaving rp (Or.inr rfl)

end
end Astra.Hamming
