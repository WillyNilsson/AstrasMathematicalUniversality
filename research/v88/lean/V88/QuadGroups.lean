import V88.TileBudget
import V88.FirstTest

/-! Two integer counts suffice at a node. Their splits form a
product of antidiagonals. No coordinate counts individual words. -/
namespace V88.GridPrice
open Finset Tile
noncomputable section

abbrev Tag := ℕ × ℕ
abbrev Split := (ℕ × ℕ) × (ℕ × ℕ)
def box (n : ℕ) : Finset Tag := range (n+1) ×ˢ range (n+1)
def splits (t : Tag) : Finset Split := antidiagonal t.1 ×ˢ antidiagonal t.2
def fst (s : Split) : Tag := (s.1.1,s.2.1)
def snd (s : Split) : Tag := (s.1.2,s.2.2)
def split (x y : Tag) : Split := ((x.1,y.1),(x.2,y.2))

theorem mem_box {n : ℕ} {t : Tag} : t ∈ box n ↔ t.1 ≤ n ∧ t.2 ≤ n := by
  simp [box]

theorem card_box (n : ℕ) : #(box n) = (n+1)^2 := by simp [box,sq]

theorem few_splits {n : ℕ} {t : Tag} (ht : t ∈ box n) : #(splits t) ≤ (n+1)^2 := by
  rw [mem_box] at ht
  simp only [splits,card_product,Finset.Nat.card_antidiagonal,sq]
  exact Nat.mul_le_mul (Nat.succ_le_succ ht.1) (Nat.succ_le_succ ht.2)

theorem mem_splits {t : Tag} {s : Split} :
    s ∈ splits t ↔ fst s + snd s = t := by
  simp [splits,Prod.ext_iff,fst,snd]

theorem split_mem {t x y : Tag} : split x y ∈ splits t ↔ x+y = t := mem_splits

theorem one_split {A : Type} [AddCommMonoid A] (t x y : Tag) (a : A) :
    (∑ s ∈ splits t, if x = fst s ∧ y = snd s then a else 0) =
      if x+y=t then a else 0 := by
  have eq (s : Split) : x = fst s ∧ y = snd s ↔ s = split x y := by
    simp [Prod.ext_iff,fst,snd,split,eq_comm,and_assoc,and_left_comm]
  simp_rw [eq]
  simp only [sum_ite_eq',split_mem]

end
end V88.GridPrice
