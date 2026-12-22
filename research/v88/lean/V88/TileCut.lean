import V88.TileIdeal
import V88.TileValue

/-! Simultaneous control of precision and geometric cost before
contracting the internal wires. No asymptotic argument is used here. -/
namespace V88.Tile
open Finset
noncomputable section

variable {I A : Type} [CommRing A] {c a b : ℝ} (P : Value I A c)
    (U E : I → A) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (hu : P.cost 0 U ≤ a) (he : P.cost 0 E ≤ a+b)

include pa pb hu he

theorem upper (k j : ℕ) (hj : j ≤ 2^(2*k)) :
    P.cost (2*k) (cut U E (2*k) j) ≤ (a+52*c)*2^(2*k)+j*b := by
  let t := 2^(2*k)*a+j*b+c*budget (2*k)
  have hn : (range (j+1)).Nonempty := ⟨0,by simp⟩
  apply le_trans (P.many (2*k) (range (j+1)) (term U E (2*k)) (x := t)
     hn (by rw [card_range];omega) ?_)
  · unfold t
    linarith only [mul_le_mul_of_nonneg_left (total k) P.scalar]
  intro i hi
  refine le_trans (charges P U E pa pb hu he _ _) ?_
  unfold t
  exact add_le_add_left (add_le_add_right
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)) pb) _) _

theorem produce {J : Ideal A} (errors : ∀ i, E i ∈ J)
    (k j : ℕ) (hj : j ≤ 2^(2*k)) :
    ∃ V : Block I (2*k) → A,
      (∀ x, body (U+E) (2*k) x - V x ∈ J^(j+1)) ∧
      P.cost (2*k) V ≤ (a+52*c)*2^(2*k)+j*b :=
  ⟨cut U E (2*k) j,precision U E errors (2*k) j,upper P U E pa pb hu he k j hj⟩

end
end V88.Tile
