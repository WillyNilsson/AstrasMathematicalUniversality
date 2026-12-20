module

public import Astra.Growth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# An effective logarithmic saving for both problems
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Asymptotics
noncomputable section

variable {u r n d : ℕ}

theorem between {C D : ℕ} (cp : 1 ≤ C) (dp : 1 ≤ D) (large : 2^C ≤ n) :
    ∃ u : ℕ, 1 ≤ u ∧ 2^(C*u^D) ≤ n ∧ n < 2^(C*(u+1)^D) := by
  have pos : ∃ t : ℕ, n < 2^(C*t^D) := by
    refine ⟨n,Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_right (by decide) ?_)⟩
    exact (Nat.le_self_pow (by omega : D ≠ 0) n).trans (Nat.le_mul_of_pos_left _ cp)
  let t := Nat.find pos
  have hi : n < 2^(C*t^D) := Nat.find_spec pos
  have tp : 1 < t := by
    by_contra! h
    have le : t^D ≤ 1 := (Nat.pow_le_pow_left h D).trans_eq (one_pow _)
    have b : C*t^D ≤ C := (Nat.mul_le_mul_left C le).trans_eq (mul_one _)
    exact hi.not_ge ((Nat.pow_le_pow_right (by decide) b).trans large)
  exact ⟨t-1,by omega,le_of_not_gt (Nat.find_min pos (show t-1 < t by omega)),
    by rwa [Nat.sub_add_cancel tp.le]⟩

theorem logScale {C : ℕ} (cp : 1 ≤ C) (dp : 1 ≤ d) (up : 1 ≤ u) (np : 1 < n)
    (hi : n < 2^(C*(u+1)^d)) :
    (Real.log n) ^ (d:ℝ)⁻¹ ≤ (2*C:ℝ)*u := by
  have n1 : (1:ℝ) < n := by exact_mod_cast np
  have c1 : (1:ℝ) ≤ C := by exact_mod_cast cp
  have u1 : (1:ℝ) ≤ u := by exact_mod_cast up
  have hp := Real.log_pos n1
  apply (pow_le_pow_iff_left₀ (Real.rpow_nonneg hp.le _) (by positivity) (show d ≠ 0 by omega)).mp
  rw [Real.rpow_inv_natCast_pow hp.le (by omega)]
  have lc := Real.log_le_log (by linarith : 0 < (n:ℝ))
    (show (n:ℝ) ≤ (2:ℝ)^(C*(u+1)^d) by exact_mod_cast hi.le)
  rw [Real.log_pow] at lc
  have cexp : (C:ℝ) ≤ (C:ℝ)^d := le_self_pow₀ c1 (by omega)
  calc
    _ ≤ _ := lc
    _ ≤ (↑(C*(u+1)^d) : ℝ) * 1 := mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) (by positivity)
    _ = (C:ℝ)*((u:ℝ)+1)^d := by simp
    _ ≤ (C:ℝ)^d*(2*(u:ℝ))^d :=
      mul_le_mul cexp (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
    _ = _ := by rw [←mul_pow];ring

theorem factorCost (m : ℕ) {x : ℝ} (xp : 1 ≤ x) :
    ((1+4/x)^m-1)*x ≤ 5^m-1 := by
  have pos : 0 < x := by linarith
  induction m with
  | zero => simp
  | succ m ih =>
    have ub : 1 + 4/x ≤ 5 := by
      have : 4/x ≤ 4 := (div_le_iff₀ pos).mpr (by linarith)
      linarith
    have h := pow_le_pow_left₀ (by positivity) ub m
    calc
      _ = ((1+4/x)^m-1)*x + 4*(1+4/x)^m := by rw [pow_succ];field_simp;ring
      _ ≤ _ := by rw [pow_succ];linarith

theorem simultaneous (rp : 1 ≤ r) (up : 1 ≤ u) (hn : threshold r u ≤ n) :
    exactDensity r n ∈ Set.Icc (1:ℝ) ((1+4/(u:ℝ))^(2*r+1)) ∧
    ballDensity r n ∈ Set.Icc (1:ℝ) ((1+4/(u:ℝ))^(2*r+1)) := by
  obtain ⟨C,cov,b⟩ := explicitBound rp up n hn
  have vb := volumeBound n r
  have vs := (Nat.mul_le_mul_left _ (sphere_le_ball n r)).trans vb
  obtain ⟨X,hx,sx⟩ := minimum_attained cov
  obtain ⟨Y,hy,sy⟩ := minimum_attained cov.covers
  refine ⟨⟨?_,densityUpper up vs ((Nat.mul_le_mul_left _ (minimum_le cov)).trans b)⟩,
    ⟨?_,densityUpper up vb ((Nat.mul_le_mul_left _ (minimum_le cov.covers)).trans b)⟩⟩
  · rw [exactDensity,le_div_iff₀ (by positivity),one_mul,←sx]
    exact_mod_cast exactLower hx
  · rw [ballDensity,le_div_iff₀ (by positivity),one_mul,←sy]
    exact_mod_cast ballLower hy

theorem saving (rp : 1 ≤ r) (deg : degree r ≤ d) {f : ℕ → ℝ}
    (which : f = exactDensity r ∨ f = ballDensity r) :
    (fun n => f n - 1) =O[atTop] (fun n : ℕ => Real.log n ^ (-(d:ℝ)⁻¹)) := by
  have cp : 1 ≤ coeff r := by unfold coeff;omega
  have dp : 1 ≤ d := by unfold degree at deg;nlinarith
  apply IsBigO.of_bound ((5:ℝ)^(2*r+1) * (2*coeff r))
  filter_upwards [eventually_ge_atTop (2^coeff r : ℕ),eventually_ge_atTop (2:ℕ)] with n large np
  obtain ⟨u,up,lo,hi⟩ := between cp dp large
  have fit : threshold r u ≤ n :=
    (thresholdGrowth r up).trans ((Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right up deg))).trans lo)
  have bd := simultaneous rp up fit
  have hx : f n ∈ Set.Icc (1:ℝ) ((1+4/(u:ℝ))^(2*r+1)) :=
    which.elim (fun h => h.symm ▸ bd.1) (fun h => h.symm ▸ bd.2)
  have logp := Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega))
  have ls := logScale cp dp up (by omega : 1 < n) hi
  have lp := Real.rpow_pos_of_pos logp (d:ℝ)⁻¹
  have cost := factorCost (2*r+1) (show (1:ℝ) ≤ u by exact_mod_cast up)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1),
    Real.rpow_neg logp.le,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr lp),←div_eq_mul_inv,
    le_div_iff₀ lp]
  calc
    _ ≤ (f n - 1) * (2*(coeff r:ℝ)*u) := mul_le_mul_of_nonneg_left ls (sub_nonneg.mpr hx.1)
    _ = ((f n - 1)*u) * (2*(coeff r:ℝ)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 1) (Nat.cast_nonneg u))
      linarith

/-- Saving for the exact-sphere density, with d=(3r+8)(r+1). -/
theorem exactRate (r : ℕ) (rp : 1 ≤ r) :
    (fun n => exactDensity r n - 1) =O[atTop]
      (fun n : ℕ => Real.log n ^ (-((degree r):ℝ)⁻¹)) :=
  saving rp le_rfl (Or.inl rfl)

/-- Saving for the ordinary ball density. -/
theorem ballRate (r : ℕ) (rp : 1 ≤ r) :
    (fun n => ballDensity r n - 1) =O[atTop]
      (fun n : ℕ => Real.log n ^ (-((degree r):ℝ)⁻¹)) :=
  saving rp le_rfl (Or.inr rfl)

theorem draftRate (r : ℕ) (rp : 1 ≤ r) :
    (fun n => exactDensity r n - 1) =O[atTop]
      (fun n : ℕ => Real.log n ^ (-((8*(r+1)^2:ℕ):ℝ)⁻¹)) :=
  saving rp (by unfold degree; nlinarith) (Or.inl rfl)

end
end Astra.Hamming
