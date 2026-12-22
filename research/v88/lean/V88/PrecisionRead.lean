import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Reconstruction from one value with a known grid separation.
The coefficients may have different denominators. -/
namespace V88.Padding
noncomputable section

def packed (Q : ℝ) : ℕ → (ℕ → ℝ) → ℝ
  | 0, _ => 0
  | n+1, f => f 0 + packed Q n (fun i => f (i+1))/Q

theorem bounded {Q A : ℝ} (big : 2 ≤ Q) (ha : 0 ≤ A) (n : ℕ)
    (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ A) :
    |packed Q n f| ≤ 2*A := by
  have pq : 0 < Q := by linarith
  induction n generalizing f with
  | zero => simp [packed,ha]
  | succ n ih =>
    rw [packed]
    apply (abs_add_le _ _).trans
    rw [abs_div,abs_of_pos pq]
    have v := ih (fun i => f (i+1)) (fun i => hf _)
    have t : |packed Q n (fun i => f (i+1))| / Q ≤ A := by
      exact (div_le_iff₀ pq).mpr (by linarith [mul_le_mul_of_nonneg_left big ha])
    linarith [hf 0]

theorem separated {Q A δ : ℝ} (big : 2 ≤ Q) (ha : 0 ≤ A)
    (room : 8*A ≤ δ*Q) (n : ℕ)
    (f g : ℕ → ℝ) (hf : ∀ i, |f i| ≤ A) (hg : ∀ i, |g i| ≤ A)
    (grid : ∀ i, f i ≠ g i → δ ≤ |f i-g i|)
    (close : 2*Q^n*|packed Q n f - packed Q n g| < δ) :
    ∀ i < n, f i = g i := by
  induction n generalizing f g with
  | zero => intro i hi; omega
  | succ n ih =>
    have pq : 0 < Q := by linarith
    have ge : (1:ℝ) ≤ Q^(n+1) := one_le_pow₀ (by linarith)
    let x := packed Q n (fun i => f (i+1))
    let y := packed Q n (fun i => g (i+1))
    have bx : |x| ≤ 2*A := bounded big ha _ _ (fun i => hf _)
    have by' : |y| ≤ 2*A := bounded big ha _ _ (fun i => hg _)
    have tail : 2*|(x-y)/Q| ≤ δ := by
      rw [abs_div,abs_of_pos pq,← mul_div_assoc]
      exact (div_le_iff₀ pq).mpr (by linarith [abs_sub x y])
    change 2*Q^(n+1)*|(f 0+x/Q)-(g 0+y/Q)| < δ at close
    have a : 2*|(f 0+x/Q)-(g 0+y/Q)| < δ := by
      linarith [mul_le_mul_of_nonneg_right ge (abs_nonneg ((f 0+x/Q)-(g 0+y/Q)))]
    have first : f 0 = g 0 := by
      by_contra e
      have u := abs_sub ((f 0+x/Q)-(g 0+y/Q)) ((x-y)/Q)
      rw [sub_div,show f 0+x/Q-(g 0+y/Q)-(x/Q-y/Q) = f 0-g 0 by ring] at u
      rw [sub_div] at tail
      linarith [grid 0 e]
    rw [first,add_sub_add_left_eq_sub,← sub_div,abs_div,abs_of_pos pq,pow_succ] at close
    have c : 2*Q^n*|x-y| < δ := by
      rwa [show 2*(Q^n*Q)*(|x-y|/Q)=2*Q^n*|x-y| by field_simp] at close
    intro i hi
    cases i with
    | zero => exact first
    | succ i =>
      exact ih (fun j => f (j+1)) (fun j => g (j+1))
        (fun j => hf _) (fun j => hg _) (fun j => grid _) c i (by omega)

end
end V88.Padding
