import V88.MatchRows

/-! Any row observation homogeneous of one of three degrees.
The quadratic case includes every coefficient of a Gram matrix. -/
namespace V88.Match
open Finset Submodule

variable {n : ℕ} {R V S I J : Type} [CommRing R] [AddCommGroup V] [Module R V]
  [Fintype I] [Fintype J] [CommSemiring S] {r : ℕ}
  (v : Weights n) (w : Weights 1) (X : I → V) (Y : J → V)

def test (f : V → S) (X : I → V) := ∑ i, f (X i)

theorem observe (f : V → S) (hf : ∀ (m : ℕ) (x : V), f ((m:R) • x) = (m:S)^r*f x)
    (a b : Slot → ℕ) :
    test f (joined R a b X Y) =
      (↑(∑ i, a i^r) : S)*test f X + (↑(∑ i, b i^r) : S)*test f Y := by
  simp only [test,Fintype.sum_sum_type,Fintype.sum_prod_type,joined,Sum.elim_inl,
    Sum.elim_inr,hf,Nat.cast_sum,Nat.cast_pow,← mul_sum,← sum_mul]

theorem same (f : V → S) (hf : ∀ (m : ℕ) (x : V), f ((m:R) • x) = (m:S)^r*f x)
    (h : r = 1 ∨ r = 2 ∨ r = 3) :
    test f (joined R v.a (back w n) X Y) = test f (joined R v.a (back w n) Y X) := by
  rw [observe X Y f hf,observe Y X f hf,equal v w h,add_comm]

theorem pair_test (n : ℕ) (hn : 0 < n)
    (hX : ∀ j, (n:R) • Y j ∈ span R (Set.range X))
    (hY : ∀ i, (n:R) • X i ∈ span R (Set.range Y)) :
    ∃ (U : (Slot × I) ⊕ (Slot × J) → V) (W : (Slot × J) ⊕ (Slot × I) → V),
    span R (Set.range U) = span R (Set.range X) ∧
    span R (Set.range W) = span R (Set.range Y) ∧
      ∀ (d : ℕ), d = 1 ∨ d = 2 ∨ d = 3 →
        ∀ f : V → S, (∀ (m : ℕ) (x : V), f ((m:R) • x) = (m:S)^d*f x) →
          test f U = test f W := by
  obtain ⟨a⟩ := exists_weights hn
  obtain ⟨b⟩ := exists_weights Nat.one_pos
  exact ⟨_,_,rows a b X Y hX,rows a b Y X hY, fun _ h f hf => same a b X Y f hf h⟩

end V88.Match
