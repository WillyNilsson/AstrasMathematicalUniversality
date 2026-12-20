module

public import Astra.Counting
public import Astra.Lift

/-!
# Enlarging arbitrary exact covers

Use the bits of the original cube as syndrome coordinates. The base code
itself is the target set. No linearity assumption is needed on that code.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {m n v r : ℕ} {C : Finset (Word m)}

def unitColumn (i : Fin m) : Word m := fun j => if i = j then 1 else 0

theorem Exact.unitSyndrome (cov : Exact r C) : Generates r unitColumn C ∅ := by
  intro x _
  obtain ⟨y,hy,hd⟩ := cov x
  refine ⟨y,hy,difference y x,hd,?_⟩
  funext j
  rw [Pi.add_apply, Finset.sum_apply j _ unitColumn]
  have add : ∀ a b : ZMod 2, a + (if b ≠ a then 1 else 0) = b := by decide
  simpa [unitColumn,difference] using add (y j) (x j)

/-- Each of m bits is replaced by a block indexed by the second field.
Extra unused columns are allowed. -/
theorem Exact.inflateField (cov : Exact r C) (B : Type) [Field B] [Fintype B]
    [Module (ZMod 2) B] (labels : m ≤ Fintype.card B) (fit : m * Fintype.card B ≤ n) :
    ∃ D : Finset (Word n), Exact r D ∧ D.card * (2^m * (Fintype.card B)^r) ≤ 2^n * C.card := by
  obtain ⟨β⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin m) (β:=B)
    (by rw [Fintype.card_fin];exact labels)
  have gen : Generates r (lifted r unitColumn β) (C ×ˢ {0}) ∅ := by
    simpa only [empty_product] using cov.unitSyndrome.lift β
  obtain ⟨D,covD,price⟩ := transfer (n:=n) gen
    (by rw [Fintype.card_prod,Fintype.card_fin];exact fit)
  rw [Fintype.card_prod,wordCard,Fintype.card_fun,Fintype.card_fin,card_product,
    card_singleton,mul_one] at price
  exact ⟨D,covD,price⟩

theorem Exact.inflate (cov : Exact r C) (vp : 1 ≤ v)
    (labels : m ≤ 2^v) (fit : m * 2^v ≤ n) :
    ∃ D : Finset (Word n), Exact r D ∧ D.card * (2^m * (2^v)^r) ≤ 2^n * C.card := by
  let B := GaloisField 2 v
  let _ : Fintype B := Fintype.ofFinite B
  have ord : Fintype.card B = 2^v := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 v (by omega)
  rw [←ord] at labels fit ⊢
  exact cov.inflateField B labels fit

end
end Astra.Hamming
