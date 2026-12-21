module

public import Astra.SplitWidth
public import Astra.Partition

/-!
# A power saving at every length for radius two

When x is a sufficiently large power of two, n ≥ 128 x^20 suffices
for an excess at most 110/x². The same code works for both metrics.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Asymptotics
open scoped Classical
noncomputable section

variable {n j x z B : ℕ}

namespace Split

theorem partition (big : 128 ≤ x) (sz : x=2^j) (first : Dense x) (last : Dense (4*x^2))
    (large : 128*x^20 ≤ n) :
    ∃ B, 0 < B ∧ x^2*(n+1) ≤ (x^2+50)*B ∧
      PartitionSize n B := by
  let m := prepLength (2*j)-1
  let M := prepBase (2*j)
  have xp : 0 < x := by omega
  have eq : x^2=2^(2*j) := by rw [sz,mul_comm 2 j,pow_mul]
  obtain ⟨mb,ml⟩ := prepDyadic eq
  have mp : 0 < m := by
    have q : 0 < x^2 := by positivity
    unfold m
    omega
  have hi : m ≤ 4*(x^2)^2+3*x^2 := by unfold m;omega
  have d : x^2 ≤ (x^2)^2 := Nat.le_self_pow (by decide) _
  have small : m ≤ 7*x^4 := by linarith only [hi,d]
  have mt : m ≤ (4*x^2)^2 := by linarith only [hi,d,Nat.zero_le m]
  have seed : x^2*m ≤ (x^2+1)*M := by
    unfold M
    rw [mb]
    linarith only [Nat.mul_le_mul_left (x^2) hi,Nat.zero_le ((x^2)^2)]
  obtain ⟨w,t,src,fit,en,loss⟩ := colorWidth big first mp small seed large
  obtain ⟨r,h,line,rp,le,side⟩ := finalAlphabet big last mt en
  have pos : 0 < M := by unfold M prepBase;positivity
  refine ⟨M*r,by positivity,?_,(seedSize (recursiveColors (2*j)).2).byLines src line le fit⟩
  have gain : (x^2+45)*(x^2+1) ≤ x^2*(x^2+50) := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < x^2 by positivity)
  linarith only [Nat.mul_le_mul_left (x^2) loss,Nat.mul_le_mul_left ((x^2+45)*M) side,
    Nat.mul_le_mul_right (M*r) gain]

theorem witness (big : 128 ≤ x) (sz : x=2^j) (first : Dense x) (last : Dense (4*x^2))
    (large : 128*x^20 ≤ n) :
    ∃ B, 0 < B ∧ x^2*(n+1) ≤ (x^2+50)*B ∧
      ∃ D : Finset (Word n), Exact 2 D ∧ D.card*B^2 ≤ 2*2^n := by
  obtain ⟨B,pos,h,proof⟩ := partition big sz first last large
  exact ⟨B,pos,h,proof.small⟩

theorem prices (big : 128 ≤ x) (np : 0 < n) (pos : 0 < B) (hi : x^2*(n+1) ≤ (x^2+50)*B)
    (code : ∃ D : Finset (Word n), Exact 2 D ∧ D.card*B^2 ≤ 2*2^n) :
    exactDensity 2 n ∈ Set.Icc (1:ℝ) (1+110/(x:ℝ)^2) ∧
    ballDensity 2 n ∈ Set.Icc (1:ℝ) (1+110/(x:ℝ)^2) := by
  obtain ⟨D,cov,h⟩ := code
  have xp : 0 < x := by omega
  have loss : (x^2+50)^2 ≤ (x^2+110)*x^2 := by nlinarith
  have upper (k : ℕ) (hk : k ≤ volume n 2) : (2:ℝ)*k/↑(B^2:ℕ) ≤ 1+110/(x:ℝ)^2 := by
    have vol : 2*k ≤ (n+1)^2 := by linarith only [hk,ballDouble n,np]
    have nat : 2*k*x^2 ≤ (x^2+110)*B^2 := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < x^2 by positivity)
      calc
        _ ≤ (x^2*(n+1))^2 := by linarith only [Nat.mul_le_mul_left ((x^2)^2) vol]
        _ ≤ ((x^2+50)*B)^2 := Nat.pow_le_pow_left hi _
        _ ≤ _ := by linarith only [Nat.mul_le_mul_right (B^2) loss]
    rw [show (1:ℝ)+110/(x:ℝ)^2=((x:ℝ)^2+110)/(x:ℝ)^2 by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast nat
  obtain ⟨a,b⟩ := densityPairCost (by positivity) cov h
  obtain ⟨X,hx,sx⟩ := minimum_attained cov
  obtain ⟨Y,hy,sy⟩ := minimum_attained cov.covers
  refine ⟨⟨?_,a.trans (upper _ (sphere_le_ball _ _))⟩,⟨?_,b.trans (upper _ le_rfl)⟩⟩
  · rw [exactDensity,le_div_iff₀ (by positivity),one_mul,←sx]
    exact_mod_cast exactLower hx
  · rw [ballDensity,le_div_iff₀ (by positivity),one_mul,←sy]
    exact_mod_cast ballLower hy

theorem scaleChoice (J n : ℕ) (big : 128*(2^J)^20 ≤ n) :
    ∃ j ≥ J, 128*(2^j)^20 ≤ n ∧ n ≤ (8*(2^j)^2)^10 := by
  have low : 2^(J*20) ≤ n/128 := by
    rw [pow_mul,Nat.le_div_iff_mul_le (by decide),mul_comm]
    exact big
  have pp : n/128 ≠ 0 := (lt_of_lt_of_le (by positivity) low).ne'
  let j := Nat.log 2 (n/128)/20
  have g : J ≤ j := (Nat.le_div_iff_mul_le (by decide)).mpr
    ((Nat.le_log_iff_pow_le (by decide) pp).mpr low)
  have h : j*20 ≤ Nat.log 2 (n/128) := Nat.div_mul_le_self _ _
  have u : Nat.log 2 (n/128) < (j+1)*20 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_succ_self _)
  refine ⟨j,g,?_,?_⟩
  · rw [mul_comm,←Nat.le_div_iff_mul_le (by decide),←pow_mul]
    exact (Nat.le_log_iff_pow_le (by decide) pp).mp h
  · have e := (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mp
      ((Nat.log_lt_iff_lt_pow (by decide) pp).mp u)
    rw [add_mul,one_mul,pow_add,pow_mul] at e
    linarith only [e,Nat.zero_le n]

theorem powerRate {f : ℕ → ℝ} (which : f = exactDensity 2 ∨ f = ballDensity 2) :
    (fun n => f n - 1) =O[atTop] (fun n : ℕ => (n:ℝ)^(-(1/10:ℝ))) := by
  obtain ⟨J,gap⟩ := dyadicDense
  apply IsBigO.of_bound (880:ℝ)
  filter_upwards [eventually_ge_atTop (128*(2^J)^20)] with n large
  obtain ⟨j,hj,low,hi⟩ := scaleChoice J n large
  let x := 2^j
  have np : 0 < n := (show 0 < 128*(2^j)^20 by positivity).trans_le low
  obtain ⟨big,first,last⟩ := gap j hj x rfl
  obtain ⟨B,pos,h,code⟩ := witness big rfl first last low
  have both := prices big np pos h code
  have bound : f n ∈ Set.Icc (1:ℝ) (1+110/(x:ℝ)^2) := by
    rcases which with rfl|rfl
    · exact both.1
    · exact both.2
  have xp : 0 < x := by omega
  have rt : (n:ℝ)^((10:ℝ)⁻¹) ≤ 8*(x:ℝ)^2 := by
    have h' : (n:ℝ) ≤ (8*(x:ℝ)^2)^10 := by exact_mod_cast hi
    have u := Real.rpow_le_rpow (by positivity) h'
      (show (0:ℝ) ≤ (↑(10:ℕ):ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by decide)] at u
    exact_mod_cast u
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr bound.1),
    Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    one_div,Real.rpow_neg (by positivity),←div_eq_mul_inv]
  apply (show f n-1 ≤ 110/(x:ℝ)^2 by linarith only [bound.2]).trans
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [rt]

end Split

theorem exactTwoPowerRate :
    (fun n => exactDensity 2 n-1) =O[atTop] (fun n : ℕ => (n:ℝ)^(-(1/10:ℝ))) :=
  Split.powerRate (Or.inl rfl)

theorem ballTwoPowerRate :
    (fun n => ballDensity 2 n-1) =O[atTop] (fun n : ℕ => (n:ℝ)^(-(1/10:ℝ))) :=
  Split.powerRate (Or.inr rfl)

end
end Astra.Hamming
