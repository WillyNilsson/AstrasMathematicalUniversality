module

public import Astra.ManyPrice
public import Astra.RowTemplate

/-!
# Quantitative binary exact-sphere partitions at fixed radius r ≥ 3

All integer lengths above the cutoff occur. The same quantitative
rate holds for the two minimum densities by taking a smallest class.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Asymptotics
open scoped Classical
noncomputable section

variable {m n r b w t u v q h k a : ℕ} {Y A G I : Type}

open Sequential

theorem manyBound (rp : 3 ≤ r) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ u, 1 ≤ u → ∀ n ≥ 2^(C*binaryLength u*u^(r^2-1)), Rich r u n := by
  obtain ⟨J,gap⟩ := Split.dyadicDense
  let L := 4*templateCoeff r*5^(r^2-1)
  let C := J+50+r+L
  refine ⟨7+20*C,by omega,?_⟩
  intro u up n large
  let t := binaryLength u
  let h := t*u^(r^2-1)
  have tp : 1 ≤ t := Nat.succ_pos _
  have sq : 2 ≤ r^2 := by nlinarith
  have uh : u ≤ h := (Nat.le_self_pow (by omega : r^2-1 ≠ 0) u).trans
    (Nat.le_mul_of_pos_left _ tp)
  have hp := up.trans uh
  have lg : 5*u ≤ 2^(t+3) := by
    rw [add_comm,pow_add]
    exact Nat.mul_le_mul (by decide)
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) u).le
  obtain ⟨I,G,_,_,_,_,w,gen,pos,sz,price⟩ := template rp
    (show 1 ≤ 5*u by omega) (by omega : 1 ≤ t+3) lg
  let j := C*h
  have cv : C ≤ j := Nat.le_mul_of_pos_right _ hp
  have hj : J ≤ j := by unfold C at cv;omega
  obtain ⟨big,first,last⟩ := gap j hj _ rfl
  have xl : 128*(2^j)^20 ≤ n := by
    apply le_trans _ large
    rw [show (128:ℕ)=2^7 by decide,←pow_mul,←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    change 7+j*20 ≤ (7+20*C)*t*u^(r^2-1)
    unfold j h at *
    linarith only [hp]
  have ample : (50+r)*u ≤ 2^j := ((Nat.mul_le_mul
    (show 50+r ≤ C by unfold C;omega) uh).trans (Nat.lt_two_pow_self (n:=j)).le)
  have small : Fintype.card I ≤ 2^j := by
    apply sz.trans
    apply Nat.pow_le_pow_right (by decide)
    rw [mul_pow 5 u]
    have x : t+3 ≤ 4*t := by omega
    apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (templateCoeff r) x)).trans
    apply le_trans (b:=L*h)
    · unfold L h;exact le_of_eq (by ring)
    exact Nat.mul_le_mul_right _ (show L ≤ C by unfold C;omega)
  have money : 50*u ≤ 2^j := (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)).trans ample
  have pad : u*r ≤ 2^j := by rw [mul_comm];exact
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)).trans ample
  exact Split.grow up big first last pos small money pad xl (singleTarget gen le_rfl) price

theorem manyPartitionRate (r : ℕ) (rp : 3 ≤ r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n : ℕ in atTop, ∃ (Y : Type) (_ : Fintype Y),
      SphereColors n r Y ∧ (volume n r:ℝ) ≤
        (1+K*(Real.log n / Real.log (Real.log n))^(-((r^2-1:ℕ):ℝ)⁻¹))*Fintype.card Y := by
  obtain ⟨C,cp,estimate⟩ := manyBound rp
  let d := r^2-1
  have dp : 1 ≤ d := by
    have : 2 ≤ r^2 := by nlinarith
    unfold d
    omega
  refine ⟨(5:ℝ)^(2*r+1) * (16*C),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2^C : ℕ),eventually_ge_atTop (16:ℕ)] with n large np
  obtain ⟨u,up,b,lo,hi⟩ := betweenLog cp dp large
  obtain ⟨Y,_,col,bd⟩ := (estimate _ up _ lo).colors up
  refine ⟨Y,inferInstance,col,bd.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))⟩
  let p := Real.log n / Real.log (Real.log n)
  have logp : 0 < p :=
    div_pos (by linarith [(logLarge np).1]) (by linarith [(logLarge np).2,logTwoBounds.1])
  have ls := logLogScale cp dp up np b hi
  have lp := Real.rpow_pos_of_pos logp (d:ℝ)⁻¹
  have cost := factorCost (2*r+1) (show (1:ℝ) ≤ u by exact_mod_cast up)
  rw [←sub_le_iff_le_add',Real.rpow_neg logp.le,←div_eq_mul_inv,le_div_iff₀ lp]
  by_cases neg : (1+4/(u:ℝ))^(2*r+1)-1 ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg neg lp.le).trans (by positivity)
  have prod := mul_le_mul_of_nonneg_left ls (le_of_not_ge neg)
  linarith only [prod,mul_le_mul_of_nonneg_right cost (by positivity : 0 ≤ (16*C:ℝ))]

theorem manySaving (rp : 3 ≤ r) {f : ℕ → ℝ}
    (which : f = exactDensity r ∨ f = ballDensity r) :
    (fun n => f n - 1) =O[atTop]
      (fun n : ℕ => (Real.log n / Real.log (Real.log n)) ^ (-((r^2-1:ℕ):ℝ)⁻¹)) := by
  obtain ⟨C,cp,estimate⟩ := manyBound rp
  have sq : 2 ≤ r^2 := by nlinarith
  exact sharpRateOfEstimate cp (by omega : 1 ≤ r^2-1)
    (fun u up n hn => (estimate u up n hn).estimate) which

theorem exactManyRate (r : ℕ) (rp : 3 ≤ r) :
    (fun n => exactDensity r n - 1) =O[atTop]
      (fun n : ℕ => (Real.log n / Real.log (Real.log n)) ^ (-((r^2-1:ℕ):ℝ)⁻¹)) :=
  manySaving rp (Or.inl rfl)

theorem ballManyRate (r : ℕ) (rp : 3 ≤ r) :
    (fun n => ballDensity r n - 1) =O[atTop]
      (fun n : ℕ => (Real.log n / Real.log (Real.log n)) ^ (-((r^2-1:ℕ):ℝ)⁻¹)) :=
  manySaving rp (Or.inr rfl)

end
end Astra.Hamming
