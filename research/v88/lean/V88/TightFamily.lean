import V88.TightSpan

/-! Simultaneous construction of all presentations before specifying
the row tests or the embeddings. -/
namespace V88.Tight
open Finset Submodule Match

theorem simultaneous {A V I R : Type} [Fintype A] [Fintype I] [AddCommGroup V]
    [CommRing R] [Module R V] (a : A → V) (z : I → A → ℤ)
    (n : ℕ) (hn : 0 < n) :
    ∃ B : (I → Bool) → (I × Part A × Slot) → V,
      (∀ c, (∀ k, n • a k ∈ span R (originals a z c)) →
         span R (Set.range (B c)) = span R (originals a z c)) ∧
      (∀ (S : Type) [CommSemiring S] (c d : I → Bool) (f : V → S) (r : ℕ),
         r = 1 ∨ r = 2 ∨ r = 3 →
         (∀ (m : ℕ) (x : V), f (m • x) = (m:S)^r*f x) →
         (∑ j, f (B c j)) = ∑ j, f (B d j)) ∧
      (∀ (S : Type) [CommRing S] (c : I → Bool) (L M : V →+ S),
         (∑ j, L (B c j) * M (B c j)) =
         28 * (n:S)^2 * (∑ i, ∑ k, (z i k:S)^2) * ∑ k, L (a k) * M (a k)) := by
  obtain ⟨v⟩ := exists_weights hn
  obtain ⟨w⟩ := exists_weights Nat.one_pos
  refine ⟨augmented v w a z,fun c h => preserve v w a z c h,?_,?_⟩
  · intro S inst c d f r hr hf
    exact (observe v w a z c f hr hf).trans (observe v w a z d f hr hf).symm
  intro S inst c L M
  exact gram v w a z c L M

end V88.Tight
