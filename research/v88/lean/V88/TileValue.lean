import V88.TileBudget

/-! Quantify the cost of the exact polynomial coefficients at every
level. A zero array can have cost zero in this nonnegative convention. -/
namespace V88.Tile
open Finset Polynomial
noncomputable section

structure Value (I A : Type) [CommRing A] (c : ℝ) where
  cost : ∀ h : ℕ, (Block I h → A) → ℝ
  scalar : 0 ≤ c
  zero : ∀ h, cost h 0 = 0
  pair : ∀ h (a b : Block I h → A), cost (h+1) (join a b) ≤ cost h a + cost h b
  many : ∀ h {B : Type} (s : Finset B) (f : B → Block I h → A) {x : ℝ},
    s.Nonempty → s.card ≤ 2^h+1 → (∀ i ∈ s, cost h (f i) ≤ x) →
    cost h (∑ i ∈ s, f i) ≤ x + c * fee h

variable {I A : Type} [CommRing A] {c a b : ℝ}
    (P : Value I A c) (U E : I → A)
    (pa : 0 ≤ a) (pb : 0 ≤ b) (hu : P.cost 0 U ≤ a) (he : P.cost 0 E ≤ a+b)

include pa pb hu he

theorem charges (h j : ℕ) :
    P.cost h (term U E h j) ≤ 2^h*a + j*b + c*budget h := by
  induction h generalizing j with
  | zero =>
    simp only [pow_zero,one_mul,budget,mul_zero,add_zero]
    rcases j with _|_|j
    · have eq : term U E 0 0 = U := by
        funext x
        simp [term,word]
      rw [eq]
      simpa using hu
    · have eq : term U E 0 1 = E := by
        funext x
        simp [term,word]
      rw [eq]
      simpa using he
    · rw [vanish _ _ _ _ (by simp),P.zero]
      positivity
  | succ h ih =>
    by_cases hj : 2^(h+1) < j
    · rw [vanish U E _ j hj,P.zero]
      have := P.scalar
      have := budget_nn (h+1)
      positivity
    rw [split,budget]
    let t := 2^(h+1)*a+j*b+c*(2*budget h)
    have hn : (antidiagonal j).Nonempty := ⟨(j,0),mem_antidiagonal.mpr (by simp)⟩
    refine le_trans (P.many (h+1) (antidiagonal j)
      (fun z => join (term U E h z.1) (term U E h z.2)) (x := t)
      hn (by rw [Finset.Nat.card_antidiagonal]; omega) ?_) (le_of_eq (by unfold t; ring))
    intro z hz
    refine le_trans (P.pair _ _ _) (le_trans (add_le_add (ih z.1) (ih z.2)) ?_)
    have ez : (z.1:ℝ)+z.2 = j := by
      exact_mod_cast (show z.1+z.2 = j from mem_antidiagonal.mp hz)
    unfold t
    rw [← ez,pow_succ]
    exact le_of_eq (by ring)

end
end V88.Tile
