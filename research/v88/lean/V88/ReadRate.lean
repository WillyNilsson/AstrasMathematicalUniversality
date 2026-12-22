import V88.ReadTest

/-! A rank bound using bit lengths, uniform over the output sizes. -/
namespace V88.ReadRank
noncomputable section

theorem bits {r k B b H : ℕ}
    (cmp : (2^b+1)^k ≤ (2*(2^B*2^b*2^H)+1)^r) : b*k ≤ (B+b+H+2)*r := by
  have sm : 2*(2^B*2^b*2^H)+1 ≤ (2:ℕ)^(B+b+H+2) := by
    rw [← pow_add,← pow_add,pow_add _ _ 2]
    have := Nat.two_pow_pos (B+b+H)
    omega
  have le : (2:ℕ)^(b*k) ≤ (2:ℕ)^((B+b+H+2)*r) := by
    rw [pow_mul,pow_mul]
    exact (Nat.pow_le_pow_left (Nat.le_succ _) k).trans (cmp.trans (Nat.pow_le_pow_left sm r))
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

variable {X R C : Type} [Fintype X] [Fintype R] [Fintype C]

theorem comparison (U D : X → ℤ) (L : R → C → X → ℤ) {B b H : ℕ}
    (seen : transfers U D (2^(B+b))) (size : ∀ i, magnitude L i ≤ 2^B)
    (hu : ∀ i, |U i| ≤ 2^H) : b*rank L D ≤ (B+b+H+2)*rank L U := by
  rw [pow_add] at seen
  exact bits (finite U D L seen (by simpa) (H := 2^H) (by simpa))

theorem uniform (U D : X → ℤ) (L : R → C → X → ℤ) {n J : ℕ} (p : 0 < n)
    (seen : transfers U D (2^(n+n))) (size : ∀ i, magnitude L i ≤ 2^n)
    (hu : ∀ i, |U i| ≤ 2^(n*J)) : rank L D ≤ (J+4)*rank L U := by
  have e := comparison U D L seen size hu
  have bound : n+n+n*J+2 ≤ n*(J+4) := by nlinarith
  apply (Nat.mul_le_mul_left_iff p).mp
  rw [← mul_assoc]
  exact e.trans (Nat.mul_le_mul_right _ bound)

end
end V88.ReadRank
