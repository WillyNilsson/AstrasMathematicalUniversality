module

public import Astra.WindowPrice

/-!
# Translating any sufficiently short prime window into a density bound

The window is an explicit premise. Nothing in this module assumes any
arithmetical conjecture or adds an axiom.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Asymptotics
open scoped Classical
noncomputable section

def PartitionEstimate (r : ℕ) (u : ℝ) :=
  ∀ᶠ n : ℕ in atTop, ∃ (Y : Type) (_ : Fintype Y), SphereColors n r Y ∧
    (volume n r:ℝ) ≤ (1+1280*(n:ℝ)^(-u))*Fintype.card Y

variable {a b d X L B z q p j m M N n t g k r : ℕ}

namespace Short

theorem dyadicScale (dp : 0 < d) (kp : 3*d ≤ k) (J : ℕ)
    (low : 2048^d*(2^J)^k ≤ n^d) :
    ∃ j ≥ J, 2048^d*(2^j)^k ≤ n^d ∧ n^d ≤ (32*2^j)^k := by
  have pos : 0 < k := by omega
  have pp : 0 < 2048^d := by positivity
  have start : 2^(J*k) ≤ n^d/2048^d := by
    rw [pow_mul,Nat.le_div_iff_mul_le pp,mul_comm]
    exact low
  have nn := (lt_of_lt_of_le (by positivity) start).ne'
  let j := Nat.log 2 (n^d/2048^d)/k
  have g : J ≤ j := (Nat.le_div_iff_mul_le pos).mpr
    ((Nat.le_log_iff_pow_le (by decide) nn).mpr start)
  have h : j*k ≤ Nat.log 2 (n^d/2048^d) := Nat.div_mul_le_self _ _
  have u : Nat.log 2 (n^d/2048^d) < (j+1)*k :=
    (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  refine ⟨j,g,?_,?_⟩
  · rw [mul_comm,←Nat.le_div_iff_mul_le pp,←pow_mul]
    exact (Nat.le_log_iff_pow_le (by decide) nn).mp h
  · have e := (Nat.div_lt_iff_lt_mul pp).mp
      ((Nat.log_lt_iff_lt_pow (by decide) nn).mp u)
    have cmp : 2048^d ≤ 16^k := by
      exact (Nat.pow_le_pow_left (by decide : 2048 ≤ 16^3) d).trans
        ((pow_mul 16 3 d).ge.trans (Nat.pow_le_pow_right (by decide) kp))
    rw [pow_mul,pow_succ',mul_comm] at e
    exact e.le.trans ((Nat.mul_le_mul_right _ cmp).trans_eq (by rw [←mul_pow,←mul_assoc,show (16:ℕ)*2=32 by decide]))

theorem estimate (dp : 0 < d) (kp : 3*d ≤ k) (N : ℕ)
    (cert : ∀ j n : ℕ, 128 ≤ 2^j → N ≤ 2^j → 2048^d*(2^j)^k ≤ n^d → Quality r n (2^j)) :
    PartitionEstimate r ((d:ℝ)/k) := by
  obtain ⟨J,H⟩ := pow_unbounded_of_one_lt (N+128) (by decide : (1:ℕ) < 2)
  have K : 0 < k := by omega
  filter_upwards [eventually_ge_atTop (2048^d*(2^J)^k)] with n large
  have np : 0 < n := (show 0 < 2048^d*(2^J)^k by positivity).trans_le large
  obtain ⟨j,hj,low,hi⟩ := dyadicScale dp kp J (large.trans (Nat.le_self_pow dp.ne' _))
  have big := H.trans_le (Nat.pow_le_pow_right (by decide) hj)
  obtain ⟨Y,_,col,bd⟩ := cert j n (by omega) (by omega) low
  let z := 2^j
  have zp : 0 < z := by unfold z;positivity
  have rt : (n:ℝ)^((d:ℝ)/k) ≤ 32*(z:ℝ) := by
    have h' : (n:ℝ)^d ≤ (32*(z:ℝ))^k := by exact_mod_cast hi
    have h := Real.rpow_le_rpow (by positivity) h'
      (show (0:ℝ) ≤ (↑k:ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by positivity) K.ne'] at h
    rw [div_eq_mul_inv,Real.rpow_natCast_mul (by positivity)]
    exact h
  have firstPrice : (volume n r:ℝ) ≤ (1+40/(z:ℝ))*Fintype.card Y := by
    rw [show (1:ℝ)+40/(z:ℝ)=((z:ℝ)+40)/z by field_simp,
      div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    exact_mod_cast bd
  refine ⟨Y,inferInstance,col,firstPrice.trans (mul_le_mul_of_nonneg_right
    (add_le_add_right ?_ _) (Nat.cast_nonneg _))⟩
  rw [Real.rpow_neg (by positivity),←div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [rt]

end Short

theorem PrimeWindow.power (gap : PrimeWindow a b) (dp : 0 < d) (ab : a = b+d) :
    PartitionEstimate 1 ((d:ℝ)/(d+2*a)) ∧ PartitionEstimate 2 ((d:ℝ)/(3*d+2*a)) := by
  obtain ⟨N,g⟩ := gap
  have h₁ := Short.estimate dp (by omega : 3*d ≤ 1*d+2*a) N (r:=1)
    (fun _ _ big en large => Short.one g dp ab big en large)
  have h₂ := Short.estimate dp (by omega : 3*d ≤ 3*d+2*a) N (r:=2)
    (fun _ _ big en large => Short.two g dp ab big en rfl large)
  push_cast at h₁ h₂
  rw [one_mul] at h₁
  exact ⟨h₁,h₂⟩

theorem PrimeWindow.for525 (gap : PrimeWindow 40 21) :
    PartitionEstimate 1 (19/99) ∧ PartitionEstimate 2 (19/137) := by
  have h := gap.power (by decide : 0 < 19) (by decide)
  norm_num at h ⊢
  exact h

theorem PrimeWindow.for520 (gap : PrimeWindow 25 13) :
    PartitionEstimate 1 (6/31) ∧ PartitionEstimate 2 (6/43) := by
  have h := gap.power (by decide : 0 < 12) (by decide)
  norm_num at h ⊢
  exact h

theorem PartitionEstimate.covers {u : ℝ} (p : PartitionEstimate r u) :
    (fun n => exactDensity r n-1) =O[atTop] (fun n : ℕ => (n:ℝ)^(-u)) ∧
    (fun n => ballDensity r n-1) =O[atTop] (fun n : ℕ => (n:ℝ)^(-u)) := by
  have common {f : ℕ → ℝ} (which : f=exactDensity r ∨ f=ballDensity r) :
      (fun n => f n-1) =O[atTop] (fun n : ℕ => (n:ℝ)^(-u)) := by
    apply IsBigO.of_bound (1280:ℝ)
    filter_upwards [p] with n ok
    obtain ⟨Y,_,col,price⟩ := ok
    have h := col.densities price
    have bd : f n ∈ Set.Icc (1:ℝ) _ := which.elim (fun e => e.symm ▸ h.1) (fun e => e.symm ▸ h.2)
    rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr bd.1),Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
    linarith only [bd.2]
  exact ⟨common (Or.inl rfl),common (Or.inr rfl)⟩

end
end Astra.Hamming
