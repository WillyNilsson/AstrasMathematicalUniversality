import V88.ReadRate

/-! A violating pencil gives an actual small integer separator from
one of its rows, with a bound on the column coefficients. -/
namespace V88.ReadRank
open Finset
noncomputable section

variable {X R C : Type} [Fintype X] [Fintype R] [Fintype C]

theorem witness (U D : X → ℤ) (L : R → C → X → ℤ) {B b H : ℕ}
    (size : ∀ i, magnitude L i ≤ B) (hu : ∀ i, |U i| ≤ H)
    (strict : (2*(B*b*H)+1)^rank L U < (b+1)^rank L D) :
    ∃ (T : Type) (_ : Fintype T) (e : T → C) (a : T → ℤ) (i : R),
      Function.Injective e ∧ (∀ j, |a j| ≤ b) ∧
      (∑ x, |pulled L e a i x| ≤ (B:ℤ)*b) ∧
      (∀ r, pulled L e a r ⬝ᵥ U = 0) ∧ pulled L e a i ⬝ᵥ D ≠ 0 := by
  by_contra fail
  apply strict.not_ge
  refine count (eval L U) (eval L D) _ _ ?_ ?_
  · intro T inst e inj a small kill i
    rw [evaluate]
    by_contra bad
    exact fail ⟨T,inst,e,a,i,inj,small,(control L inj a small i).trans
      (mul_le_mul_of_nonneg_right (size i) (by positivity)),
      fun r => by rw [← evaluate]; exact kill r,bad⟩
  · intro T _ e inj a small i
    rw [evaluate,Nat.cast_mul,Nat.cast_mul]
    exact (value U hu _).trans (mul_le_mul_of_nonneg_right
      ((control L inj a small i).trans
        (mul_le_mul_of_nonneg_right (size i) (by positivity))) (by positivity))

theorem reverse_bits (U D : X → ℤ) (L : R → C → X → ℤ) {B b H : ℕ}
    (size : ∀ i, magnitude L i ≤ 2^B) (hu : ∀ i, |U i| ≤ 2^H)
    (strict : (B+b+H+2)*rank L U < b*rank L D) :
    ∃ h : X → ℤ, (∑ x, |h x| ≤ 2^(B+b)) ∧ h ⬝ᵥ U = 0 ∧ h ⬝ᵥ D ≠ 0 := by
  obtain ⟨T,_,e,a,i,_,_,bound,kill,read⟩ := witness U D L (B := 2^B) (b := 2^b)
    (H := 2^H) (by simpa) (by simpa) (lt_of_not_ge (fun h => strict.not_ge (bits h)))
  refine ⟨_,?_,kill i,read⟩
  simpa [pow_add] using bound

end
end V88.ReadRank
