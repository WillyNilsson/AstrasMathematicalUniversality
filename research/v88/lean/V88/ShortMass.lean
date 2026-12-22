import V88.ShortCommon
import Mathlib.Analysis.Real.Sqrt

/-! Any simultaneous bounded reading on the frequent sign patterns
forces the common set of rows to be small. -/
namespace V88.Short
open Finset
noncomputable section

variable {X Y S : Type} [Fintype Y] [DecidableEq X]

theorem energy (H : X → Y → ℝ)
    (orth : ∀ i j, ∑ y, H i y * H j y = if i = j then (Fintype.card Y : ℝ) else 0)
    (T : Finset X) :
    (∑ y, (∑ x ∈ T, H x y)^2) = Fintype.card Y * (T.card : ℝ) := by
  simp only [sq,Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have hg (x : X) (hx : x ∈ T) :
      ∑ y, ∑ z ∈ T, H x y * H z y = (Fintype.card Y : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [orth]
    simp [hx]
  rw [Finset.sum_congr rfl hg]
  simp [mul_comm]

theorem one_term (T : Finset X) (H : X → Y → ℝ)
    (orth : ∀ i j, ∑ y, H i y * H j y = if i = j then (Fintype.card Y : ℝ) else 0)
    (a : Y → ℝ) (b : ℝ) (hb : 0 ≤ b) (ha : ∀ y, |a y| ≤ b) :
    (∑ y, a y * (∑ x ∈ T, H x y)) ≤ Fintype.card Y * b * Real.sqrt T.card := by
  have hh : ∑ y, a y ^ 2 ≤ (Fintype.card Y : ℝ)*b^2 := by
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun y _ =>
      (show a y ^ 2 ≤ b^2 by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (ha y) 2))
  apply le_of_sq_le_sq _ (by positivity)
  apply (Finset.sum_mul_sq_le_sq_mul_sq _ a _).trans
  rw [energy H orth T,mul_pow,Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_right hh (by positivity :
    0 ≤ (Fintype.card Y : ℝ)*T.card)).trans (le_of_eq (by ring))

variable [Fintype S] [Nonempty Y]

theorem mass (T : Finset X) (ht : T.Nonempty)
    (H : S → X → Y → ℝ)
    (orth : ∀ s i j, ∑ y, H s i y * H s j y = if i = j then (Fintype.card Y : ℝ) else 0)
    (a : S → Y → ℝ) (b C : ℝ) (hb : 0 ≤ b) (ha : ∀ s y, |a s y| ≤ b)
    (hc : Fintype.card S * b ≤ C)
    (h : ∀ y, (T.card:ℝ)/2 ≤ ∑ x ∈ T, ∑ s, a s y * H s x y) :
    (T.card:ℝ) ≤ 4*C^2 := by
  have hx : (Fintype.card Y : ℝ) * (T.card/2) ≤
      (Fintype.card Y : ℝ)*C*Real.sqrt T.card := by
    calc
      _ = ∑ _y : Y, (T.card:ℝ)/2 := by simp
      _ ≤ ∑ y, ∑ x ∈ T, ∑ s, a s y * H s x y :=
        Finset.sum_le_sum fun y _ => h y
      _ = ∑ s, ∑ y, a s y * ∑ x ∈ T, H s x y := by
        simp_rw [Finset.sum_comm (s := T) (t := (univ : Finset S)),← Finset.mul_sum]
        rw [Finset.sum_comm]
      _ ≤ ∑ _s : S, (Fintype.card Y:ℝ)*b*Real.sqrt T.card :=
        Finset.sum_le_sum fun s _ => one_term T (H s) (orth s) (a s) b hb (ha s)
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        calc
          _ = (Fintype.card Y:ℝ)*(Fintype.card S*b)*Real.sqrt T.card := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by positivity))
            (by positivity)
  have hp : (0:ℝ) < Fintype.card Y := by positivity
  rw [mul_assoc, mul_le_mul_iff_right₀ hp] at hx
  have ht' : 0 < (T.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr ht
  have hs : Real.sqrt T.card ≤ 2*C := by
    apply (mul_le_mul_iff_left₀ (Real.sqrt_pos.mpr ht')).mp
    rw [← sq,Real.sq_sqrt ht'.le]
    linarith
  have hu := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
  rw [Real.sq_sqrt ht'.le] at hu
  nlinarith

end
end V88.Short
