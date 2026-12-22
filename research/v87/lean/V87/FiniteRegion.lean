import V87.Region
import OAI.NumberTheory.ExtendedRiemannHypothesis.Label.CenteredPrice
import OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.LocalCost

/-!
The same two-region formula for OpenAI's centered price. It uses
cost_reveal under the trivial absolute value without any extra
geometric assumption on the price.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis Real Finset
open scoped Classical

noncomputable section

namespace V87.FiniteRegion

variable {Ω X Y D E S K : Type} [Zero S] [DecidableEq S] [Field K]
  [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]
  {w : Finset S → ℝ} (p : Price w (trivAV K)) {A B C : Finset S}

theorem tell (V : View S Ω) (x : Ω → X) (ab : A ⊆ B)
    (a : 0 ∈ A) (known : ∀ i ∈ A, V.Has i x) :
    p.center (V ⊔ View.copies B x) ≤ p.center V + (w B - w A) * log (Fintype.card X) := by
  rw [← WithBot.coe_le_coe, WithBot.coe_add, Price.coe_center, Price.coe_center,
    View.center_sup_left]
  have h := p.cost_reveal V.center 1 x A B ⟨0,a⟩
    (fun i hi => (known i hi).mono (by exact le_sup_left))
  rw [union_eq_right.mpr ab, Nat.card_eq_fintype_card] at h
  exact h

def regions (A B C : Finset S) (x : Ω → X) (y : Ω → Y) : View S Ω :=
  View.copies A id ⊔ View.copies B x ⊔ View.copies C y

theorem size (a : 0 ∈ A) (ab : A ⊆ B) (ac : A ⊆ C)
    (add : w (B ∪ C) + w A = w B + w C)
    (f : Ω ≃ X × D) (g : Ω ≃ Y × E) :
    p.center (regions A B C (fun s => (f s).1) (fun s => (g s).1)) =
      Region.cost (w A) (w B) (w C) Ω X Y := by
  let L : View S Ω := View.copies A id
  let R := L ⊔ View.copies B (fun s => (f s).1)
  let P := R ⊔ View.copies C (fun s => (g s).1)
  let Q := P ⊔ View.copies B (fun s => (f s).2)
  let T := Q ⊔ View.copies C (fun s => (g s).2)
  have upX := tell p L (fun s => (f s).1) ab a
    (fun _ hp _ _ h => congrArg (fun s => (f s).1) (h hp))
  have upY := tell p R (fun s => (g s).1) ac a
    (fun _ hp _ _ h => congrArg (fun s => (g s).1) (h.1 hp))
  have loX := tell p P (fun s => (f s).2) ab a
    (fun _ hp _ _ h => congrArg (fun s => (f s).2) (h.1.1 hp))
  have loY := tell p Q (fun s => (g s).2) ac a
    (fun _ hp _ _ h => congrArg (fun s => (g s).2) (h.1.1.1 hp))
  have full : View.copies (B ∪ C) (id : Ω → Ω) ≤ T := by
    intro i s t h hi
    rcases mem_union.mp hi with h'|h'
    · exact f.injective (Prod.ext (h.1.1.1.2 h') (h.1.2 h'))
    · exact g.injective (Prod.ext (h.1.1.2 h') (h.2 h'))
  have upper := upY.trans (add_le_add_left upX _)
  have lower := (p.center_mono full).trans (loY.trans (add_le_add_left loX _))
  change p.center P = _
  apply le_antisymm
  · have eq : p.center L = w A * log (Fintype.card Ω) := by
      rw [show L = View.copies A (id : Ω → Ω) from rfl, Price.center_copies,
        insert_eq_of_mem a, Nat.card_eq_fintype_card]
    rw [eq] at upper
    exact upper
  · rw [Price.center_copies, insert_eq_of_mem (mem_union_left _ (ab a)),
      Nat.card_eq_fintype_card, Region.complete f g add] at lower
    exact le_of_add_le_add_right (le_of_add_le_add_right lower)

end V87.FiniteRegion
