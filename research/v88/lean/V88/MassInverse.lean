import V88.MassPool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Reconstruction in the full space of absolutely summable signed
masses. No finite-support restriction on input, output or error. -/
namespace V88.View
open Finset
open scoped NNReal
noncomputable section

structure Decoder (X Y : Type*) where
  read : Bins X Y
  child : Bins X X
  b : ℝ
  gt : 1 < b

namespace Decoder
variable {X Y : Type*} (A : Decoder X Y)

theorem pos : 0 < A.b := zero_lt_one.trans A.gt

def ratio : ℝ≥0 := ⟨1/A.b, (one_div_pos.mpr A.pos).le⟩

def step (t : Mass Y) (w : Mass X) : Mass X :=
  (1/A.b) • ((2:ℝ) • A.read.gather t - A.child.gather w)

theorem contract (t : Mass Y) : ContractingWith A.ratio (A.step t) := by
  constructor
  · rw [← NNReal.coe_lt_coe]
    change 1/A.b < 1
    exact (div_lt_one A.pos).mpr A.gt
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [step,step,dist_smul₀,dist_sub_left,Real.norm_eq_abs,
    abs_of_pos (one_div_pos.mpr A.pos)]
  exact mul_le_mul_of_nonneg_left (A.child.lipschitz x y) (one_div_pos.mpr A.pos).le

def recover (t : Mass Y) : Mass X :=
  ContractingWith.fixedPoint (A.step t) (A.contract t)

theorem fits (t : Mass Y) (w : Mass X)
    (h : ∀ i, 2*(∑ j ∈ A.read.bin i, t j) = A.b*w i + ∑ j ∈ A.child.bin i, w j) :
    A.recover t = w := by
  apply Eq.symm
  apply (A.contract t).fixedPoint_unique
  apply lp.ext
  funext i
  change 1/A.b * (2*(∑ j ∈ A.read.bin i, t j) - ∑ j ∈ A.child.bin i, w j) = w i
  rw [h,add_sub_cancel_right]
  have hb := A.pos
  field_simp

theorem stable (t u : Mass Y) :
    dist (A.recover t) (A.recover u) ≤ 2/(A.b-1)*dist t u := by
  have hp := A.pos
  have hg := A.gt
  have h (x : Mass X) : dist (A.step t x) (A.step u x) ≤ 1/A.b * (2*dist t u) := by
    rw [step,step,dist_smul₀,dist_sub_right,dist_smul₀,Real.norm_eq_abs,
      abs_of_pos (one_div_pos.mpr hp),Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (A.read.lipschitz t u)
      (by norm_num)) (one_div_pos.mpr hp).le
  apply le_trans ((A.contract t).fixedPoint_lipschitz_in_map (A.contract u) h)
  change 1/A.b * (2*dist t u) / (1-1/A.b) ≤ 2/(A.b-1)*dist t u
  rw [div_le_iff₀ (sub_pos.mpr ((div_lt_one hp).mpr hg))]
  have hq : 0 < A.b-1 := by linarith
  field_simp
  linarith

theorem iterate (t : Mass Y) (w : Mass X) (n : ℕ) :
    dist ((A.step t)^[n] w) (A.recover t) ≤
      (1 / A.b)^n * dist w (A.recover t) := by
  have p := A.pos
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    have fix : A.step t (A.recover t) = A.recover t := (A.contract t).fixedPoint_isFixedPt
    have le := (A.contract t).dist_le_mul ((A.step t)^[n] w) (A.recover t)
    rw [fix] at le
    exact le.trans (mul_le_mul_of_nonneg_left ih (one_div_pos.mpr p).le)

end Decoder
end
end V88.View
