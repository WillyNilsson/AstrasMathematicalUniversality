import V88.TileFrame
import V88.TileCut

/-! A concrete square with 4^k tiles has 2^k independent letters
on each of the two axes. Truncate once, before reading its boundary. -/
namespace V88.Tile
open Finset
noncomputable section

@[instance_reducible] def blockFin (Q : Type) [Fintype Q] : (k : ℕ) → Fintype (Block Q k)
  | 0 => inferInstanceAs (Fintype Q)
  | k+1 => by
    letI := blockFin Q k
    exact inferInstanceAs (Fintype (Block Q k × Block Q k))

attribute [local instance] blockFin

def square (Q : Type) [Fintype Q] :
    (k : ℕ) → Frame (Block (Ends Q Q) (2*k)) (Block Q k) (Block Q k)
  | 0 => { S := Unit, fin := inferInstance, feed := fun o _ => o }
  | k+1 => (square Q k).step.step

variable {Q A : Type} [Fintype Q] [CommRing A]

theorem strands (k : ℕ) :
    Fintype.card (Block Q k) = (Fintype.card Q)^(2^k) := by
  induction k with
  | zero =>
    change Fintype.card Q = _
    simp
  | succ k ih =>
    change Fintype.card (Block Q k × Block Q k) = _
    rw [Fintype.card_prod,ih,pow_succ,mul_two,pow_add]

theorem connect (k : ℕ) :
    (square Q k).read (body (wires A) (2*k)) = wires A := by
  induction k with
  | zero =>
    funext o
    rw [Frame.read]
    change (∑ _ : Unit, (wires A (X := Q) (Y := Q)) o) = _
    simp
    rfl
  | succ k ih =>
    exact Frame.pass _ _ (Frame.pass _ _ ih)

theorem lift {c a b : ℝ} (P : Value (Ends Q Q) A c)
    (U E : Ends Q Q → A) {J : Ideal A} (errors : ∀ i, E i ∈ J)
    (full : U+E = wires A) (pa : 0 ≤ a) (pb : 0 ≤ b)
    (hu : P.cost 0 U ≤ a) (he : P.cost 0 E ≤ a+b) (k j : ℕ)
    (hj : j ≤ 2^(2*k)) :
    ∃ V : Block (Ends Q Q) (2*k) → A,
      (∀ o, wires A o - (square Q k).read V o ∈ J^(j+1)) ∧
      P.cost (2*k) V ≤ (a+52*c)*2^(2*k)+j*b := by
  obtain ⟨V,hv,bv⟩ := produce P U E pa pb hu he errors k j hj
  refine ⟨V,fun o => ?_,bv⟩
  have eq := (square Q k).congr _ _ hv o
  rwa [full,connect] at eq

end
end V88.Tile
