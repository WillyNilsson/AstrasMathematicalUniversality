module

public import Astra.Tune
public import Astra.LogRate

/-!
# An all-length rate for radius two

The length threshold for an excess O(1/z) is z^(401 z) for z = 2^j,
j ≥ 13. This asymptotic estimate and the much smaller ten-percent
certificate use the same lifting lemma, with different alphabet choices.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Asymptotics Astra.Alphabet
open scoped Classical
noncomputable section

variable {b n m u q s z p h t v w j : ℕ}

set_option exponentiation.threshold 500 in
theorem tunedWitness (jp : 13 ≤ j) (large : tuneThreshold j ≤ n) :
    ∃ B, 0 < B ∧ 2^j*(n+1) ≤ (2^j+1005)*B ∧
      ∃ D : Finset (Word n), Exact 2 D ∧ D.card*B^2 ≤ 2*2^n := by
  let z := 2^j
  have big : 8192 ≤ z := Nat.pow_le_pow_right (by decide : 0 < 2) jp
  have zp : 0 < z := by omega
  obtain ⟨q,r⟩ := rough_exists jp (rfl : z=2^j)
  obtain ⟨s,v,sp,vp,lo,hi⟩ := tuning r big rfl large
  have seed : prepLength j ≤ z^3 := by
    have e : 4*z^2+3*z ≤ 7*z^2 := by nlinarith
    rw [(prepDyadic (rfl : z=2^j)).2]
    exact e.trans (by rw [show z^3=z*z^2 by ring];exact Nat.mul_le_mul_right _ (by omega))
  obtain ⟨h,line,bd⟩ := roughLines r big (by omega : 0 < s) (seed.trans (Nat.pow_le_pow_right zp sp))
  have width := widthLoss r big rfl line bd
  have enough : prepLength j ≤ 2^v := by
    have hh : z^3=2^(3*j) := by unfold z;rw [mul_comm,pow_mul]
    exact seed.trans (hh.le.trans (Nat.pow_le_pow_right (by decide) vp.le))
  have qp := r.positive
  have eq : 2^(j*400)=z^400 := pow_mul 2 _ _
  refine ⟨_,by unfold prepBase;positivity,hi,line.scale (u:=j*400) (by omega) (by
    rw [eq];exact r.size zp) enough ?_⟩
  rw [eq]
  apply Nat.le_of_mul_le_mul_left _ zp
  linarith only [lo,Nat.mul_le_mul_right (2^v) width]

theorem tunedBound (jp : 13 ≤ j) (large : tuneThreshold j ≤ n) :
    exactDensity 2 n ∈ Set.Icc (1:ℝ) (1+2200/2^j) ∧
    ballDensity 2 n ∈ Set.Icc (1:ℝ) (1+2200/2^j) := by
  obtain ⟨B,pos,hi,C,cov,h⟩ := tunedWitness jp large
  have np : 0 < n := (show 0 < tuneThreshold j by unfold tuneThreshold;positivity).trans_le large
  obtain ⟨x,y⟩ := densityPairCost (by positivity) cov h
  have big : 8192 ≤ 2^j := Nat.pow_le_pow_right (by decide : 0 < 2) jp
  have loss : (2^j+1005)^2 ≤ (2^j+2200)*2^j := by nlinarith only [big]
  have upper (k : ℕ) (hk : k ≤ volume n 2) : (2:ℝ)*k/↑(B^2:ℕ) ≤ 1+2200/2^j := by
    have vol : 2*k ≤ (n+1)^2 := by linarith only [hk,ballDouble n,np]
    have nat : 2*k*2^j ≤ (2^j+2200)*B^2 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^j by positivity)
      calc
        _ ≤ (2^j*(n+1))^2 := by linarith only [Nat.mul_le_mul_left ((2^j)^2) vol]
        _ ≤ ((2^j+1005)*B)^2 := Nat.pow_le_pow_left hi _
        _ ≤ _ := by linarith only [Nat.mul_le_mul_right (B^2) loss]
    rw [show (1:ℝ)+2200/2^j=(2^j+2200)/2^j by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast nat
  obtain ⟨X,hx,sx⟩ := minimum_attained cov
  obtain ⟨Y,hy,sy⟩ := minimum_attained cov.covers
  refine ⟨⟨?_,x.trans (upper _ (sphere_le_ball _ _))⟩,⟨?_,y.trans (upper _ le_rfl)⟩⟩
  · rw [exactDensity,le_div_iff₀ (by positivity),one_mul,←sx]
    exact_mod_cast exactLower hx
  · rw [ballDensity,le_div_iff₀ (by positivity),one_mul,←sy]
    exact_mod_cast ballLower hy

theorem tunedRate {f : ℕ → ℝ} (which : f = exactDensity 2 ∨ f = ballDensity 2) :
    (fun n => f n - 1) =O[atTop] (fun n : ℕ => Real.log (Real.log n) / Real.log n) := by
  apply IsBigO.of_bound ((2200:ℝ)*(16*802))
  obtain ⟨K,big⟩ : ∃ K : ℕ, 802*13*4096 ≤ K := ⟨_,le_rfl⟩
  filter_upwards [eventually_ge_atTop (2^K : ℕ),
    eventually_ge_atTop (2^802:ℕ), eventually_ge_atTop (16:ℕ)] with n large base np
  obtain ⟨u,up,b,lo,hi⟩ := betweenLog (C:=802) (d:=1) (by decide) le_rfl base
  have jp : 13 ≤ binaryLength u := by
    by_contra! h
    have e := (dyadic u up).2
    have lt : u+1 ≤ 4096 := by
      have l : u < 2^binaryLength u := by unfold binaryLength;rw [pow_succ'];exact e
      exact l.trans_le (Nat.pow_le_pow_right (by decide : 0<2) (show binaryLength u ≤ 12 by omega))
    have ld : binaryLength (u+1) ≤ 13 := by
      have lg : Nat.log 2 (u+1) ≤ Nat.log 2 4096 := Nat.log_mono_right lt
      unfold binaryLength
      exact Nat.succ_le_succ lg
    apply hi.not_ge
    refine le_trans (Nat.pow_le_pow_right (by decide) ?_) large
    rw [pow_one]
    exact (Nat.mul_le_mul (Nat.mul_le_mul_left _ ld) lt).trans big
  have hn : tuneThreshold (binaryLength u) ≤ n := by
    have e : 2^binaryLength u ≤ 2*u := by
      unfold binaryLength
      rw [pow_succ']
      exact Nat.mul_le_mul_left _ (dyadic u up).1
    apply le_trans _ lo
    apply Nat.pow_le_pow_right (by decide)
    rw [pow_one]
    linarith only [Nat.mul_le_mul_left (401*binaryLength u) e]
  have bd := tunedBound jp hn
  have hx : f n ∈ Set.Icc (1:ℝ) (1+2200/2^binaryLength u) :=
    which.elim (fun h => h.symm ▸ bd.1) (fun h => h.symm ▸ bd.2)
  have pl : 0 < Real.log n := by linarith [(logLarge np).1]
  have pp : 0 < Real.log (Real.log n) := by linarith [(logLarge np).2,logTwoBounds.1]
  have ls := logLogScale (C:=802) (d:=1) (by decide) le_rfl up np b hi
  norm_num only [Nat.cast_one,inv_one,Real.rpow_one,Nat.cast_ofNat] at ls
  have price : (f n - 1)*u ≤ 2200 := by
    have small : (u:ℝ) ≤ 2^binaryLength u := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) u).le
    apply (mul_le_mul_of_nonneg_left small (sub_nonneg.mpr hx.1)).trans
    apply (le_div_iff₀ (by positivity)).mp
    linarith only [hx.2]
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hx.1),
    Real.norm_eq_abs,abs_of_pos (div_pos pp pl),←mul_div_assoc,le_div_iff₀ pl]
  have sc := (div_le_iff₀ pp).mp ls
  linarith only [mul_le_mul_of_nonneg_left sc (sub_nonneg.mpr hx.1),
    mul_le_mul_of_nonneg_right price pp.le]

theorem exactTwoRate :
    (fun n => exactDensity 2 n - 1) =O[atTop]
      (fun n : ℕ => Real.log (Real.log n) / Real.log n) :=
  tunedRate (Or.inl rfl)

theorem ballTwoRate :
    (fun n => ballDensity 2 n - 1) =O[atTop]
      (fun n : ℕ => Real.log (Real.log n) / Real.log n) :=
  tunedRate (Or.inr rfl)

end
end Astra.Hamming
