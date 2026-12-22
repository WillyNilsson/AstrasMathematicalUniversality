import V88.ExactBalance

/-! Quadratic bounds for row-stochastic matrices and weighted orthogonal rows. -/
namespace V88.ExactSupport
open Finset
noncomputable section

variable {X : Type} [Fintype X]

def Energy (A : X → X → ℝ) (q : ℝ) : Prop :=
  ∀ u : X → ℝ, (∑ y, (∑ x, u x * A x y)^2) ≤ q * ∑ x, (u x)^2

theorem weighted (p u : X → ℝ) {q : ℝ} (hq : 0 < q)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i ≤ q) :
    (∑ x, u x * p x)^2 ≤ q * ∑ x, (u x)^2 * p x := by
  let a := ∑ x, u x * p x
  have hh (x : X) : 0 ≤ q^2*(u x ^ 2*p x) - 2*q*a*(u x*p x) + a^2*p x := by
    convert mul_nonneg (sq_nonneg (q*u x-a)) (hp x) using 1
    ring
  have ht := Finset.sum_nonneg (s := univ) (fun x _ => hh x)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    ← Finset.mul_sum,← Finset.mul_sum] at ht
  change a^2 ≤ _
  apply (mul_le_mul_iff_right₀ hq).mp
  have hu := mul_le_mul_of_nonneg_left hs (sq_nonneg a)
  change 0 ≤ q^2*(∑ x, u x ^ 2*p x) - 2*q*a*a + a^2*∑ x, p x at ht
  linarith

theorem stochastic {A : X → X → ℝ} {q : ℝ} (hq : 0 < q)
    (hn : ∀ x y, 0 ≤ A x y) (hr : ∀ x, ∑ y, A x y = 1)
    (hc : ∀ y, ∑ x, A x y ≤ q) : Energy A q := by
  intro u
  calc
    _ ≤ ∑ y, q * ∑ x, u x ^ 2*A x y :=
      Finset.sum_le_sum fun y _ => weighted (fun x => A x y) u hq (fun x => hn x y) (hc y)
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp_rw [← Finset.mul_sum,hr,mul_one]

theorem orth [DecidableEq X] (H : X → X → ℝ)
    (ho : ∀ i j, ∑ y, H i y * H j y = if i = j then (Fintype.card X : ℝ) else 0)
    (c : X → ℝ) (b : ℝ) (hc : ∀ y, |c y| ≤ b) :
    Energy (fun x y => H x y * c y) (b^2 * Fintype.card X) := by
  intro u
  have he : (∑ y, (∑ x, u x * H x y)^2) =
      (Fintype.card X : ℝ) * ∑ x, u x ^ 2 := by
    simp only [sq,Finset.sum_mul_sum]
    rw [Finset.sum_comm,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    have hx (z : X) : ∑ y, u x * H x y * (u z * H z y) =
        u x * u z * (if x = z then (Fintype.card X : ℝ) else 0) := by
      rw [← ho x z,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hx]
    simp [mul_ite,mul_comm]
  rw [mul_assoc,← he,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  simp only [← mul_assoc,← Finset.sum_mul,mul_pow]
  rw [mul_comm _ (c y ^ 2)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (hc y) 2

end
end V88.ExactSupport
