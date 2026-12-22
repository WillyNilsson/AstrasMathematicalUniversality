import V88.VolumeDiagonal

/-! The other test has a zero target off the diagonal. After division by
the distance power the high part is still even on every chosen pair. -/
namespace V88.Volume
open Finset Matrix
noncomputable section

variable {X : Type} [Fintype X] [DecidableEq X]

theorem distance_cost (d k l : ℕ) (hD : Fintype.card X = 2^d)
    (t : X → X → ℕ) (ht : ∀ i j, t i j < k) (ht0 : ∀ i, t i i = 0)
    (A E : Matrix X X ℝ) (Z : Matrix X X ℤ)
    (hA : ∀ i j, |A i j| ≤ 2^l) (hE : ∀ i j, |E i j| ≤ 1/2^k)
    (he : ∀ i j, (if i = j then (1:ℝ) else 0) = 2^(t i j) * A i j + 2^k*(Z i j:ℝ) + E i j) :
    2*k*2^d ≤ (2+d)*2^d + 2*(k+l)*A.rank := by
  let W : Matrix X X ℤ := Matrix.of fun i j => -(2^(k-t i j-1) * Z i j)
  let R := (1 : Matrix X X ℤ) + (2:ℤ) • W
  let B : Matrix X X ℝ := Matrix.of fun i j => E i j / 2^(t i j)
  have hr : R.det ≠ 0 := by
    simpa [R] using odd W 1 (by decide)
  have hh (i j : X) : (R i j:ℝ) = A i j + B i j := by
    have hc := ht i j
    have hm : (2:ℝ)^(t i j)*2*2^(k-t i j-1) = 2^k := by
      rw [← pow_succ,← pow_add,show t i j + 1 + (k-t i j-1) = k by omega]
    have hi : (2:ℝ)^(t i j)*((1:Matrix X X ℤ) i j:ℝ) = if i = j then 1 else 0 := by
      by_cases h : i = j
      · subst j
        simp [ht0]
      · simp [h]
    apply mul_left_cancel₀ (by positivity : (2:ℝ)^(t i j) ≠ 0)
    simp only [R,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,W,Matrix.of_apply,
      Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_neg,B]
    rw [mul_add,mul_add,hi,he,mul_div_cancel₀ _ (by positivity),← hm]
    ring
  have hb (i j : X) : |B i j| ≤ (2:ℝ)^0/2^k := by
    simp only [B,Matrix.of_apply,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2^t i j),pow_zero]
    exact (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num))).trans (hE i j)
  simpa using cost A B d 0 k l hD (fun i j => by simpa using hA i j) hb R hr hh

end
end V88.Volume
