import V88.FourierCode
import Mathlib.LinearAlgebra.Matrix.Rank

/-! The rank of the block on two shortenings is exactly the number
of different character rows. The rank-one criterion isolates a single
interaction between disjoint words. -/

namespace V88.Hyperbolic

open scoped Classical
noncomputable section

variable {V A : Type} [AddCommGroup V] [AddCommGroup A] [Fintype V] [Fintype A]
    (B : V →+ AddChar A ℂ)

def block : Matrix V A ℂ := Matrix.of fun x y => B x y

theorem block_rank : (block B).rank = Fintype.card (Set.range B) := by
  let val : Set.range B → AddChar A ℂ := Subtype.val
  let row : AddChar A ℂ → A → ℂ := fun χ => χ
  have he : Set.range (block B).row = Set.range (row ∘ val) := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨⟨B x,x,rfl⟩,rfl⟩
    · rintro ⟨⟨w,x,rfl⟩,rfl⟩
      exact ⟨x,rfl⟩
  rw [Matrix.rank_eq_finrank_span_row, he]
  exact finrank_span_eq_card ((AddChar.linearIndependent A ℂ).comp val Subtype.val_injective)

theorem block_rank_one :
    (block B).rank = 1 ↔ ∀ x y, (B x) y = 1 := by
  rw [block_rank, Fintype.card_eq_one_iff]
  let r (x : V) : Set.range B := ⟨B x,x,rfl⟩
  constructor
  · rintro ⟨u,h⟩ x y
    have e : B x = B 0 := congrArg Subtype.val ((h (r x)).trans (h (r 0)).symm)
    rw [e, map_zero, AddChar.zero_apply]
  · intro h
    refine ⟨r 0, ?_⟩
    rintro ⟨w,x,rfl⟩
    exact Subtype.ext (AddChar.ext _ _ (fun y => (h x y).trans (h 0 y).symm))

end
end V88.Hyperbolic
