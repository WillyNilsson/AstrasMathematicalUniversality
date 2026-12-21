import V88.CarryProduct
import Mathlib.LinearAlgebra.Span.Basic

/-! A functional killing all polynomials of total degree < 2P on the
chosen set, and detecting the quotient by P there. -/

namespace V88.Carry
open Finset Submodule
noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {I : Type} [Fintype I] [DecidableEq I]

def test (p : ℕ) [Fact p.Prime] (s : ℕ) (a : I → ℕ) (f : (I → Pair p) → ZMod p) :=
  ∑ x, if p^s ∣ code x then mon a a x * f x else 0

def degreeBelow (p n : ℕ) [Fact p.Prime] (I : Type) [Fintype I] :
    Submodule (ZMod p) ((I → Pair p) → ZMod p) :=
  span (ZMod p) {f | ∃ d e : I → ℕ, (∑ i, (d i+e i)) < n ∧ f = mon d e}

omit [DecidableEq I] in
theorem count (p s : ℕ) (a d e : I → ℕ)
    (size : (∑ i,startAt p (a i) (a i)) = p^s+(p^s-1))
    (small : (∑ i, (d i + e i)) < 2*p^s) :
    p^s-1 < ∑ i,startAt p (a i+d i) (a i+e i) := by
  have cmp (i : I) :
      2*startAt p (a i) (a i) ≤ 2*startAt p (a i+d i) (a i+e i) + (d i+e i) := by
    unfold startAt
    omega
  have t := sum_le_sum (s:=univ) (fun i _ => cmp i)
  rw [← mul_sum, sum_add_distrib, ← mul_sum, size] at t
  omega

theorem kills_mon (s : ℕ) (a d e : I → ℕ)
    (size : (∑ i,startAt p (a i) (a i)) = p^s+(p^s-1))
    (small : (∑ i, (d i + e i)) < 2*p^s) : test p s a (mon d e) = 0 := by
  have h := below s (a+d) (a+e) _ (count p s a d e size small)
  have he := measure (p:=p) s 0 (a+d) (a+e)
  simp only [mul_zero,zero_add,Nat.choose_zero_right,Nat.cast_one,mul_one] at he
  rw [he] at h
  have m (x : I → Pair p) : mon (a+d) (a+e) x = mon a a x * mon d e x := by
    unfold mon
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [wt,Pi.add_apply,pow_add]
    ring
  simpa only [test,m] using h

theorem kills (s : ℕ) (a : I → ℕ)
    (size : (∑ i,startAt p (a i) (a i)) = p^s+(p^s-1))
    {f : (I → Pair p) → ZMod p} (h : f ∈ degreeBelow p (2*p^s) I) :
    test p s a f = 0 := by
  induction h using span_induction with
  | mem f h =>
    obtain ⟨d,e,small,rfl⟩ := h
    exact kills_mon s a d e size small
  | zero => simp [test]
  | add f g _ _ hf hg =>
    refine Eq.trans (b := test p s a f + test p s a g) ?_ (by rw [hf,hg,zero_add])
    unfold test
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    split <;> simp [mul_add]
  | smul b f _ hf =>
    rw [← mul_zero b,← hf]
    unfold test
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    split <;> simp [mul_left_comm]

theorem detects (s : ℕ) (a : I → ℕ) (ha : ∀ i, a i ≤ p-1)
    (size : (∑ i,startAt p (a i) (a i)) = p^s+(p^s-1))
    {f : (I → Pair p) → ZMod p}
    (hf : ∀ x, p^s ∣ code x → f x = ((code x / p^s : ℕ) : ZMod p)) :
    test p s a f ≠ 0 := by
  have h := diagonal (p:=p) s a ha
  have he := measure (p:=p) s 1 a a
  rw [mul_one] at he
  rw [size,he] at h
  convert h using 1
  unfold test
  apply sum_congr rfl
  intro i _
  split <;> simp_all only [Nat.choose_one_right]

theorem no_short_polynomial (s : ℕ) (a : I → ℕ) (ha : ∀ i, a i ≤ p-1)
    (size : (∑ i,startAt p (a i) (a i)) = p^s+(p^s-1))
    {f : (I → Pair p) → ZMod p}
    (hf : ∀ x, p^s ∣ code x → f x = ((code x / p^s : ℕ) : ZMod p)) :
    f ∉ degreeBelow p (2*p^s) I :=
  fun h => detects s a ha size hf (kills s a size h)

end
end V88.Carry
