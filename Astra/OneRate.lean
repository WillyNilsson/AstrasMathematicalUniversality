module

public import Astra.ManyColors
public import Astra.SplitWidth
public import Astra.CoreNeighbors

/-!
# A quantitative coupon coloring at radius one

With a single block there is no need for the final slope fields.
The width before fitting an arbitrary length is only 16 x^16.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Asymptotics
open scoped Classical
noncomputable section

variable {m n r b w t u v q h k a : ℕ} {Y A G I : Type}

theorem SphereColors.densities [Fintype Y] (col : SphereColors n r Y) {δ : ℝ}
    (bd : (volume n r:ℝ) ≤ δ*Fintype.card Y) :
    exactDensity r n ∈ Set.Icc (1:ℝ) δ ∧ ballDensity r n ∈ Set.Icc (1:ℝ) δ := by
  obtain ⟨C,cov,x⟩ := col.small
  obtain ⟨X,hx,sx⟩ := minimum_attained cov
  obtain ⟨B,hb,sb⟩ := minimum_attained cov.covers
  have pos : 0 < Fintype.card Y := by
    obtain ⟨f,_⟩ := col
    exact Fintype.card_pos_iff.mpr ⟨f 0⟩
  have price (k v : ℕ) (hk : k ≤ C.card) (hv : v ≤ volume n r) :
      (k:ℝ)*v/2^n ≤ δ := by
    have e : k*v*Fintype.card Y ≤ volume n r*2^n := by
      exact (show k*v*Fintype.card Y=v*(k*Fintype.card Y) by ring).le.trans
        (Nat.mul_le_mul hv ((Nat.mul_le_mul_right _ hk).trans x))
    have y : (k:ℝ)*v*Fintype.card Y ≤ volume n r*(2:ℝ)^n := by exact_mod_cast e
    rw [div_le_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ (by exact_mod_cast pos : (0:ℝ) < Fintype.card Y)
    exact y.trans ((mul_le_mul_of_nonneg_right bd (by positivity : 0 ≤ (2:ℝ)^n)).trans_eq (by ring))
  refine ⟨⟨?_,price _ _ (minimum_le cov) (sphere_le_ball _ _)⟩,
    ⟨?_,price _ _ (minimum_le cov.covers) le_rfl⟩⟩
  · rw [exactDensity,le_div_iff₀ (by positivity),one_mul,←sx]
    exact_mod_cast exactLower hx
  · rw [ballDensity,le_div_iff₀ (by positivity),one_mul,←sb]
    exact_mod_cast ballLower hb

theorem Coupon.spheres (col : Coupon b Y) (fit : b ≤ n) : SphereColors n 1 Y := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin 1 × Fin b) (β:=Fin n)
    (by simpa using fit)
  obtain ⟨p,hp⟩ := col
  refine ⟨fun x => p (readBlock f x 0),?_⟩
  intro x a
  obtain ⟨k,h⟩ := hp (readBlock f x 0) a
  exact ⟨toggle x (f (0,k)),by rw [hammingDist_comm,toggleDist],(congrArg p (readAt f x 0 k)).trans h⟩

namespace Split

theorem oneScale (J n : ℕ) (big : 16*(2^J)^16 ≤ n) :
    ∃ j ≥ J, 16*(2^j)^16 ≤ n ∧ n ≤ (8*(2^j)^2)^8 := by
  have low : 2^(J*16) ≤ n/16 := by
    rw [pow_mul,Nat.le_div_iff_mul_le (by decide),mul_comm]
    exact big
  have pp : n/16 ≠ 0 := (lt_of_lt_of_le (by positivity) low).ne'
  let j := Nat.log 2 (n/16)/16
  have g : J ≤ j := (Nat.le_div_iff_mul_le (by decide)).mpr
    ((Nat.le_log_iff_pow_le (by decide) pp).mpr low)
  have h : j*16 ≤ Nat.log 2 (n/16) := Nat.div_mul_le_self _ _
  have u : Nat.log 2 (n/16) < (j+1)*16 :=
    (Nat.div_lt_iff_lt_mul (by decide)).mp (Nat.lt_succ_self _)
  refine ⟨j,g,?_,?_⟩
  · rw [mul_comm,←Nat.le_div_iff_mul_le (by decide),←pow_mul]
    exact (Nat.le_log_iff_pow_le (by decide) pp).mp h
  · have e := (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).mp
      ((Nat.log_lt_iff_lt_pow (by decide) pp).mp u)
    rw [add_mul,one_mul,pow_add,pow_mul] at e
    linarith only [e,Nat.zero_le n]

end Split

theorem onePartitionRate :
    ∀ᶠ n : ℕ in atTop, ∃ (Y : Type) (_ : Fintype Y), SphereColors n 1 Y ∧
      (volume n 1:ℝ) ≤ (1+360*(n:ℝ)^(-(1/8:ℝ)))*Fintype.card Y := by
  obtain ⟨J,gap⟩ := Split.dyadicDense
  filter_upwards [eventually_ge_atTop (16*(2^J)^16)] with n large
  obtain ⟨j,hj,low,hi⟩ := Split.oneScale J n large
  let x := 2^j
  have np : 0 < n := (show 0 < 16*(2^j)^16 by positivity).trans_le low
  obtain ⟨big,first,_⟩ := gap j hj x rfl
  have threshold : 16*x^9*(1*x^7) ≤ n :=
    (show 16*x^9*(1*x^7)=16*x^16 by ring).le.trans low
  obtain ⟨w,t,⟨Y,_,ct,c⟩,fit,_,cost⟩ := Split.flexWidth big first (by decide : 0<1)
    (by omega : x^2*1 ≤ (x^2+1)*1) threshold
  have xp : 0 < x := by omega
  have rt : (n:ℝ)^((8:ℝ)⁻¹) ≤ 8*(x:ℝ)^2 := by
    have h' : (n:ℝ) ≤ (8*(x:ℝ)^2)^8 := by exact_mod_cast hi
    have h := Real.rpow_le_rpow (by positivity) h'
      (show (0:ℝ) ≤ (↑(8:ℕ):ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by decide)] at h
    exact_mod_cast h
  have v : volume n 1 = n+1 := by rw [volume,sum_range_succ,sum_range_one,
    Nat.choose_one_right,Nat.choose_zero_right,add_comm]
  have firstPrice : (volume n 1:ℝ) ≤ (1+45/(x:ℝ)^2)*Fintype.card Y := by
    rw [show (1:ℝ)+45/(x:ℝ)^2=((x:ℝ)^2+45)/(x:ℝ)^2 by field_simp,
      div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_comm,v,ct]
    rw [one_mul] at cost
    exact_mod_cast cost
  refine ⟨Y,inferInstance,c.spheres (by omega),firstPrice.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right ?_ _) (Nat.cast_nonneg _))⟩
  rw [one_div,Real.rpow_neg (by positivity),←div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [rt]

theorem onePowerRate {f : ℕ → ℝ} (which : f=exactDensity 1 ∨ f=ballDensity 1) :
    (fun n => f n-1) =O[atTop] (fun n : ℕ => (n:ℝ)^(-(1/8:ℝ))) := by
  apply IsBigO.of_bound (360:ℝ)
  filter_upwards [onePartitionRate] with n ok
  obtain ⟨Y,_,col,p⟩ := ok
  have h := col.densities p
  have bd : f n ∈ Set.Icc (1:ℝ) _ := which.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2)
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr bd.1),Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  linarith only [bd.2]

theorem exactOnePowerRate :
    (fun n => exactDensity 1 n-1) =O[atTop] (fun n : ℕ => (n:ℝ)^(-(1/8:ℝ))) :=
  onePowerRate (Or.inl rfl)

theorem ballOnePowerRate :
    (fun n => ballDensity 1 n-1) =O[atTop] (fun n : ℕ => (n:ℝ)^(-(1/8:ℝ))) :=
  onePowerRate (Or.inr rfl)

end
end Astra.Hamming
