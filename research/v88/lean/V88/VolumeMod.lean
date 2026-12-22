import V88.VolumeLower
import Mathlib.FieldTheory.Finite.Basic

/-! A scalar inverse up to a power of two suffices, even if the
scalar itself is not a unit. -/
namespace V88.Volume
open Finset Matrix
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

theorem odd (Z : Matrix X X ℤ) (c : ℤ) (hc : ¬ 2 ∣ c) :
    (c • (1 : Matrix X X ℤ) + (2:ℤ) • Z).det ≠ 0 := by
  let f := Int.castRingHom (ZMod 2)
  have he : f.mapMatrix (c • (1 : Matrix X X ℤ) + (2:ℤ) • Z) =
      (c:ZMod 2) • (1 : Matrix X X (ZMod 2)) := by
    ext i j
    have hz : (2 : ZMod 2) = 0 := by decide
    change ((((c • (1 : Matrix X X ℤ) + (2:ℤ) • Z) i j):ℤ) : ZMod 2) = _
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,Matrix.smul_apply,
      smul_eq_mul,smul_eq_mul,smul_eq_mul,Int.cast_add,Int.cast_mul,Int.cast_mul,
      Int.cast_ofNat,hz,zero_mul,add_zero]
    simp [Matrix.one_apply]
  have hn : (c:ZMod 2) ≠ 0 := by
    rw [Ne,ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast hc
  intro h
  have hh := congrArg f h
  rw [map_zero,RingHom.map_det,he,Matrix.det_smul,Matrix.det_one,mul_one] at hh
  exact pow_ne_zero _ hn hh

theorem scalar (Z : Matrix X X ℤ) (c : ℤ) (k : ℕ) (hc : ¬ (2:ℤ)^k ∣ c) :
    (c • (1 : Matrix X X ℤ) + (2:ℤ)^k • Z).det ≠ 0 := by
  induction k generalizing c with
  | zero => simp at hc
  | succ k ih =>
    rw [pow_succ',mul_smul]
    by_cases h : 2 ∣ c
    · obtain ⟨r,rfl⟩ := h
      rw [mul_smul,← smul_add,Matrix.det_smul]
      apply mul_ne_zero (by exact pow_ne_zero _ (by decide : (2:ℤ) ≠ 0))
      apply ih
      intro hd
      apply hc
      rw [pow_succ']
      exact mul_dvd_mul_left _ hd
    · exact odd _ c h

theorem nonsingular (R U V Z : Matrix X X ℤ) (c : ℤ) (k : ℕ)
    (hu : U * V = c • (1 : Matrix X X ℤ)) (hr : R = V + (2:ℤ)^k • Z)
    (hc : ¬ (2:ℤ)^k ∣ c) : R.det ≠ 0 := by
  have hh : U * R = c • (1 : Matrix X X ℤ) + (2:ℤ)^k • (U * Z) := by
    rw [hr,mul_add,hu,mul_smul_comm]
  have ht := scalar (U * Z) c k hc
  rw [← hh,Matrix.det_mul] at ht
  exact right_ne_zero_of_mul ht

end
end V88.Volume
