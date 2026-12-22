import V88.Fraction
import V88.Legs

/-! Field operations and giving or contracting a format at the extended price. -/

open Tensor TensorClass Partitions
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor

noncomputable section

namespace V88.Format

open scoped nonZeroDivisors

variable {X Y S A K : Type} [ValuedSeminormedRing A] [IsDomain A]
    [Field K] [Algebra A K] [IsFractionRing A K] (F : Functional A S)
    (α : AbsoluteValue K ℝ) (ha : ∀ a : A, α (algebraMap A K a) = (abv A a : ℝ))

variable [Finite Y]
section
variable [Finite X]

theorem quote_smul (L : Layout S X) (c : K) (T : X → K) :
    quote F α ha L (c • T) = α c * quote F α ha L T := by
  let := Fintype.ofFinite X
  obtain ⟨d,B,hd,hB⟩ := clear A T
  obtain ⟨e,b,he,hb⟩ := clear A (fun _ : Unit => c)
  have heq (x : X) : algebraMap A K ((b () • B) x) =
      algebraMap A K (e*d) * (c • T) x := by
    simp [hB,hb,mul_left_comm,mul_comm,mul_assoc]
  apply mul_left_cancel₀ (α.pos (show algebraMap A K (e*d) ≠ 0 by
    rw [map_mul]
    exact mul_ne_zero he hd)).ne'
  rw [quote_spec F α ha L _ _ _ heq, smul_size, ← ha, hb, map_mul, map_mul,
      map_mul, mul_mul_mul_comm, quote_spec F α ha L T d B hB]

theorem quote_tmul (L : Layout S X) (M : Layout S Y) (T : X → K) (U : Y → K) :
    quote F α ha (L.prod M) (tmul T U) = quote F α ha L T * quote F α ha M U := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Y
  obtain ⟨d,B,hd,hB⟩ := clear A T
  obtain ⟨e,C,he,hC⟩ := clear A U
  have heq (x : X × Y) : algebraMap A K (tmul B C x) =
      algebraMap A K (d*e) * tmul T U x := by
    simp [hB,hC,mul_left_comm,mul_comm,mul_assoc]
  apply mul_left_cancel₀ (α.pos (show algebraMap A K (d*e) ≠ 0 by
    rw [map_mul]
    exact mul_ne_zero hd he)).ne'
  rw [quote_spec F α ha _ _ _ _ heq, tmul_size, ← quote_spec F α ha L T d B hB,
      ← quote_spec F α ha M U e C hC, map_mul, map_mul, mul_mul_mul_comm]

theorem quote_ones (L : Layout S X) : quote F α ha L 1 ≤ 1 := by
  let := Fintype.ofFinite X
  rw [show (1 : X → K) = algebraMap A K ∘ (1 : X → A) by ext; simp, of_ring]
  exact ones F L

end

theorem quote_contract [Fintype X] (L : Layout S X) (M : Layout S Y)
    (T : X × Y → K) (U : Y → K) (h : ∀ y, U y = ∑ x, T (x,y)) :
    quote F α ha M U ≤ quote F α ha (L.prod M) T := by
  let := Fintype.ofFinite Y
  obtain ⟨d,B,hd,hB⟩ := clear A T
  let C (y : Y) := ∑ x, B (x,y)
  have hC (y : Y) : algebraMap A K (C y) = algebraMap A K d * U y := by
    simp [C,hB,h,Finset.mul_sum]
  apply le_of_mul_le_mul_left _ (α.pos hd)
  rw [quote_spec F α ha _ _ _ _ hB, quote_spec F α ha _ _ _ _ hC]
  exact contract F L M B C fun _ => rfl

end V88.Format
