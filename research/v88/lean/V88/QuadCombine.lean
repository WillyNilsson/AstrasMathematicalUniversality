import V88.QuadGroups

/-! Exact regrouping across a split, even with different data at the
leaves. The two count totals determine the retained set at the root. -/
namespace V88.GridPrice
open Finset Tile
noncomputable section

variable {W V I A : Type} [Fintype W] [Fintype V] [CommRing A]

def group (l : W → Tag) (f : W → I → A) (t : Tag) : I → A :=
  fun i => ∑ w, if l w = t then f w i else 0

def marks (l : W → Tag) (r : V → Tag) (p : W × V) : Tag := l p.1 + r p.2

theorem combine {h : ℕ} (l : W → Tag) (r : V → Tag)
    (f : W → Block I h → A) (g : V → Block I h → A) (t : Tag) :
    group (marks l r) (fun p => join (f p.1) (g p.2)) t =
      ∑ s ∈ splits t, join (group l f (fst s)) (group r g (snd s)) := by
  funext i
  simp only [group,marks,join,Fintype.sum_prod_type,Finset.sum_apply,sum_mul_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro w _
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  refine (one_split t (l w) (r v) (f w i.1 * g v i.2)).symm.trans ?_
  apply sum_congr rfl
  intro s _
  by_cases a : l w = fst s <;> by_cases b : r v = snd s <;> simp [a,b]

theorem recombine (l : W → Tag) (f : W → I → A) (s : Finset Tag) :
    ∑ t ∈ s, group l f t = ∑ w ∈ univ.filter (fun w => l w ∈ s), f w := by
  funext i
  simp only [Finset.sum_apply,group]
  rw [sum_comm,sum_filter]
  simp

end
end V88.GridPrice
