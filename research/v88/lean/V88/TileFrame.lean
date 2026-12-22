import V88.TileIdeal

/-! Wire the small rectangles through one common boundary. A join
glues the first direction and exchanges the names of the two axes.
After two joins each axis has twice as many strands. -/
namespace V88.Tile
open Finset
open scoped Classical
noncomputable section

abbrev Ends (X Y : Type) := (X × X) × (Y × Y)

def wires (A : Type) [CommRing A] {X Y : Type} (o : Ends X Y) : A :=
  if o.1.1 = o.1.2 ∧ o.2.1 = o.2.2 then 1 else 0

structure Frame (I X Y : Type) where
  S : Type
  fin : Fintype S
  feed : Ends X Y → S → I

attribute [instance] Frame.fin

variable {I X Y A : Type} [CommRing A]

def Frame.read (p : Frame I X Y) (f : I → A) (o : Ends X Y) : A :=
  ∑ a, f (p.feed o a)

def Frame.step (p : Frame I X Y) [Fintype X] : Frame (I × I) (Y × Y) X where
  S := X × p.S × p.S
  fin := inferInstance
  feed o u :=
    (p.feed ((o.2.1,u.1),(o.1.1.1,o.1.2.1)) u.2.1,
     p.feed ((u.1,o.2.2),(o.1.1.2,o.1.2.2)) u.2.2)

theorem Frame.slice (p : Frame I X Y) [Fintype X] (f : I → A)
    (o : Ends (Y × Y) X) :
    p.step.read (fun a => f a.1 * f a.2) o =
    ∑ t : X, p.read f ((o.2.1,t),(o.1.1.1,o.1.2.1)) *
        p.read f ((t,o.2.2),(o.1.1.2,o.1.2.2)) := by
  rw [Frame.read]
  change (∑ a : X × p.S × p.S, f (p.step.feed o a).1 * f (p.step.feed o a).2) = _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  rw [Fintype.sum_prod_type]
  simp only [Frame.read,Frame.step,Finset.sum_mul_sum]

theorem Frame.pass (p : Frame I X Y) [Fintype X] (f : I → A)
    (hf : p.read f = wires A) :
    p.step.read (fun a => f a.1 * f a.2) = wires A := by
  funext o
  rw [p.slice,hf]
  rw [sum_eq_single o.2.1]
  · by_cases h : o.1.1.1 = o.1.2.1 <;> simp [wires,Prod.ext_iff,h,and_comm]
  · intro t _ ht
    simp [wires, Ne.symm ht]
  · simp

theorem Frame.congr (p : Frame I X Y) (f g : I → A) {J : Ideal A}
    (h : ∀ i, f i - g i ∈ J) (o : Ends X Y) :
    p.read f o - p.read g o ∈ J := by
  rw [Frame.read,Frame.read,← sum_sub_distrib]
  exact Submodule.sum_mem _ (fun _ _ => h _)

end
end V88.Tile
