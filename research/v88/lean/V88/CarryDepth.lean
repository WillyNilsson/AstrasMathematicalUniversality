import V88.CarrySeparate
import Mathlib.Algebra.BigOperators.Fin

/-! No assumption on a moment or rank in the many-pair application. -/
namespace V88.Carry

def twice (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | s+1 => p * twice p s + 2

def weights (p s : ℕ) : Fin (twice p s + 1) → ℕ :=
  Fin.cases (p-2) (fun _ => 0)

variable {p : ℕ} [hp : Fact p.Prime]

theorem length_eq (s : ℕ) : twice p s * (p-1) + 2 = 2*p^s := by
  have ha := hp.out.two_le
  induction s with
  | zero => simp [twice]
  | succ s ih =>
    rw [twice,add_mul,mul_assoc,pow_succ']
    have h := congrArg (p * ·) ih
    rw [mul_add,mul_left_comm p 2] at h
    omega

theorem dimension (s : ℕ) :
    (∑ i,startAt p (weights p s i) (weights p s i)) = p^s+(p^s-1) := by
  have ha := hp.out.two_le
  rw [Fin.sum_univ_succ]
  simp only [weights, Fin.cases_zero, Fin.cases_succ, startAt, min_self, Nat.sub_zero,
    Finset.sum_const,Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h := length_eq (p:=p) s
  omega

theorem degree_barrier (s : ℕ)
    (f : (Fin (twice p s + 1) → Pair p) → ZMod p)
    (hf : ∀ x, p^s ∣ code x → f x = ((code x / p^s : ℕ) : ZMod p)) :
    f ∉ degreeBelow p (2*p^s) (Fin (twice p s + 1)) := by
  apply no_short_polynomial s (weights p s) _ (dimension s) hf
  intro i
  cases i using Fin.cases <;> simp [weights]
  omega

theorem saving {s : ℕ} (h : 0 < s) : 2 + (p-1)*s < 2*p^s := by
  have ha := hp.out.two_le
  have h0 : 1 + (p-1)*s ≤ p^s := by
    induction s with
    | zero => simp
    | succ k ih =>
      have h1 := Nat.mul_le_mul_right (p-1) (show 1 ≤ p^k from Nat.one_le_pow _ _ (by omega))
      rw [one_mul, Nat.mul_sub] at h1
      rw [mul_one] at h1
      rw [pow_succ,mul_add,mul_one]
      by_cases hk : k = 0
      · subst k
        simp
        omega
      have := ih (by omega)
      omega
  have ht := Nat.mul_pos (show p-1>0 by omega) h
  omega

end V88.Carry
