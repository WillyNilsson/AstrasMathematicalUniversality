module

public import Astra.Rate
public import Astra.Narrow

/-!
# Common estimates for the two-scale constructions

The parameter t bounds the binary logarithm of u. Taking t = u gives
a pure power of log n. Taking t just above log₂ u gives a sharper bound.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Asymptotics
noncomputable section

def scaleCoeff (r A B j : ℕ) := 2*r + 8 + 2*(B + (A+j)*(2*(2*B)^(r+1)))

variable {u r n d : ℕ}

/-- The field order q is between u^j and A u^j. The block count D is at
most B u^k. The division by q saves j powers of u in the height. -/
theorem binaryGrowth {A B D q j k H t : ℕ} (up : 1 ≤ u) (tp : 1 ≤ t)
    (log : u ≤ 2^t) (floor : u^j ≤ q) (cap : q ≤ A*u^j)
    (blocks : D ≤ B*u^k) (hp : 1 ≤ H) (low : k ≤ H) (power : k*(r+1) = H+j) :
    2*u*r + 2*(4*(D*q^narrowHeight r D q)^2) ≤ 2^(scaleCoeff r A B j * t * u^H) := by
  let h := narrowHeight r D q
  let G := 2*(2*B)^(r+1)
  have qp : 0 < q := lt_of_lt_of_le (by positivity) floor
  have height : h ≤ G * u^H := by
    apply Nat.le_of_mul_le_mul_right _ qp
    calc
      _ ≤ 2*(2*D)^(r+1) := by
        unfold h narrowHeight
        rw [mul_assoc]
        exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
      _ ≤ 2*(2*(B*u^k))^(r+1) := Nat.mul_le_mul_left 2
        (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 blocks) _)
      _ = G * u^H * u^j := by
        rw [←mul_assoc 2 B,mul_pow,←pow_mul,←mul_assoc 2,mul_assoc G,←pow_add,power]
      _ ≤ _ := Nat.mul_le_mul_left _ floor
  have qc : q ≤ 2^((A+j)*t) := by
    calc
      _ ≤ A*u^j := cap
      _ ≤ 2^(A*t)*(2^t)^j := Nat.mul_le_mul
        (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide)
          (Nat.le_mul_of_pos_right _ tp))) (Nat.pow_le_pow_left log _)
      _ = _ := by rw [←pow_mul,←pow_add];congr 1;ring
  have db : D ≤ B*u^H :=
    blocks.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right up low))
  let W := (B+(A+j)*G)*t*u^H
  have width : D*q^h ≤ 2^W := by
    calc
      _ ≤ 2^(B*u^H)*(2^((A+j)*t))^h :=
        Nat.mul_le_mul (db.trans Nat.lt_two_pow_self.le) (Nat.pow_le_pow_left qc h)
      _ = 2^(B*u^H + (A+j)*t*h) := by rw [←pow_mul,←pow_add]
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        apply (Nat.add_le_add (Nat.le_mul_of_pos_right _ tp)
          (Nat.mul_le_mul_left _ height)).trans_eq
        unfold W
        ring
  have aux : 2*u*r+8 ≤ (2*r+8)*t*u^H := by
    have hu : u ≤ t*u^H := by
      exact (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ tp)
    rw [mul_assoc (2*r+8),add_mul]
    exact Nat.add_le_add ((Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 hu)).trans_eq (by ring))
      (Nat.le_mul_of_pos_right _ (by positivity))
  calc
    _ = 2*u*r + 8*(D*q^h)^2 := by unfold h;ring
    _ ≤ (2*u*r+8)*(2^W)^2 := by
      rw [add_mul]
      exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left width _))
    _ ≤ 2^((2*r+8)*t*u^H)*(2^W)^2 :=
      Nat.mul_le_mul_right _ (aux.trans Nat.lt_two_pow_self.le)
    _ = _ := by rw [←pow_mul,←pow_add];congr 1;unfold W G scaleCoeff;ring

def HasEstimate (r u n : ℕ) : Prop :=
  ∃ C : Finset (Word n), Exact r C ∧
    u^(2*r+1)*(n+r)^r*C.card ≤ (u+4)^(2*r+1)*r.factorial*2^n

theorem simultaneousOfEstimate (up : 1 ≤ u) (ok : HasEstimate r u n) :
    exactDensity r n ∈ Set.Icc (1:ℝ) ((1+4/(u:ℝ))^(2*r+1)) ∧
    ballDensity r n ∈ Set.Icc (1:ℝ) ((1+4/(u:ℝ))^(2*r+1)) := by
  obtain ⟨C,cov,b⟩ := ok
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

theorem logRateOfEstimate {C : ℕ} (cp : 1 ≤ C) (dp : 1 ≤ d)
    (estimate : ∀ u, 1 ≤ u → ∀ n ≥ 2^(C*u^d), HasEstimate r u n)
    {f : ℕ → ℝ} (which : f = exactDensity r ∨ f = ballDensity r) :
    (fun n => f n - 1) =O[atTop] (fun n : ℕ => Real.log n ^ (-(d:ℝ)⁻¹)) := by
  apply IsBigO.of_bound ((5:ℝ)^(2*r+1) * (2*C))
  filter_upwards [eventually_ge_atTop (2^C : ℕ),eventually_ge_atTop (2:ℕ)] with n large np
  obtain ⟨u,up,lo,hi⟩ := between cp dp large
  have bd := simultaneousOfEstimate up (estimate _ up _ lo)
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
    _ ≤ (f n - 1) * (2*(C:ℝ)*u) := mul_le_mul_of_nonneg_left ls (sub_nonneg.mpr hx.1)
    _ = ((f n - 1)*u) * (2*(C:ℝ)) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hx.2 1) (Nat.cast_nonneg u))
      linarith

end
end Astra.Hamming
