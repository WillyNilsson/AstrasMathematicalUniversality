module

public import Astra.RepairOpt

/-!
# Shared neighbors inside a core class

Two centers at distance two have two common one-bit neighbors. Each
of those neighbors sees several points of the class. Except for the
two centers themselves the resulting lists are disjoint, and all
their entries are covered at least twice.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {n : ℕ} {I : Finset (Fin n)} {C H : Finset (Word n)}
  {x y z : Word n} {i j : Fin n}

def seenIn (x : Word n) (H : Finset (Word n)) := H.filter (fun y => hammingDist x y=1)
def supported (H : Finset (Word n)) (y : Word n) := H ∩ twoSphere y
def privateHits (C H : Finset (Word n)) (y : Word n) := H ∩ uniquePart C y
def doubleHits (C H : Finset (Word n)) (y : Word n) :=
  supported H y \ privateHits C H y

theorem privateSub (C H : Finset (Word n)) (y : Word n) :
    privateHits C H y ⊆ supported H y :=
  inter_subset_inter (subset_refl _) (filter_subset _ _)

theorem doubleAdd (C H : Finset (Word n)) (y : Word n) :
    (doubleHits C H y).card+(privateHits C H y).card=(supported H y).card :=
  card_sdiff_add_card_eq_card (privateSub C H y)

theorem toggleInj (x : Word n) : Function.Injective (toggle x) := by
  intro i j e
  by_contra ne
  have f := congrFun e i
  simp [toggle,unitColumn,Ne.symm ne] at f

theorem toggleDist (x : Word n) (i : Fin n) : hammingDist (toggle x i) x=1 := by
  simpa using toggleDistance x x i

theorem seenSize (x : Word n) (H : Finset (Word n)) :
    (seenIn x H).card = stepsOn univ (bit H) x := by
  have eq : seenIn x H = (around x H).image (toggle x) := by
    ext z
    constructor
    · intro h
      obtain ⟨mem,d⟩ := mem_filter.mp h
      obtain ⟨i,rfl⟩ := oneToggle d
      exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,mem⟩,rfl⟩
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(mem_filter.mp hi).2,(hammingDist_comm _ _).trans (toggleDist _ _)⟩
  rw [eq,card_image_of_injective _ (toggleInj x),around,card_filter]
  rfl

theorem neighborsOverlap (d : hammingDist x y=2) (H : Finset (Word n)) :
    (seenIn x H ∩ seenIn y H).card ≤ 2 := by
  have cap : (univ.filter (fun i => hammingDist (toggle x i) y=1)).card = 2 := by
    have e := hits_count (· = 1) x y
    rw [d] at e
    unfold hits at e
    simp at e
    convert e using 2
  apply le_trans _ cap.le
  apply le_trans _ (card_image_le (f:=toggle x))
  apply card_le_card
  intro t ht
  obtain ⟨a,b⟩ := mem_inter.mp ht
  obtain ⟨i,rfl⟩ := oneToggle (mem_filter.mp a).2
  exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,(hammingDist_comm _ _).trans
    (mem_filter.mp b).2⟩,rfl⟩

theorem oneOrTwo {p : Word n} (a : hammingDist p x=1) (b : hammingDist p y=1)
    (ne : y≠x) : hammingDist x y=2 := by
  obtain ⟨i,rfl⟩ := oneToggle a
  obtain ⟨j,rfl⟩ := oneToggle b
  have h := toggleDistance p (toggle p j) i
  rw [hammingDist_comm p,toggleDist] at h
  have ij : j ≠ i := fun e => ne (by rw [e])
  rw [Astra.Preparata.toggleOff _ ij] at h
  simpa using h

theorem commonList {p : Word n} (a : hammingDist p y=1) (b : hammingDist p z=1)
    (ne : z≠y) (mem : z ∈ C) :
    seenIn p H ⊆ {y,z} ∪ doubleHits C H y := by
  intro x hx
  by_cases same : x=y ∨ x=z
  · exact mem_union_left _ (by simpa using same)
  push Not at same
  obtain ⟨inH,dist⟩ := mem_filter.mp hx
  have u := oneOrTwo a dist same.1
  have v := oneOrTwo b dist same.2
  refine mem_union_right _ (mem_sdiff.mpr ⟨mem_inter.mpr ⟨inH,mem_filter.mpr
    ⟨mem_univ _,(hammingDist_comm _ _).trans u⟩⟩,?_⟩)
  intro h
  exact ne ((mem_filter.mp (mem_inter.mp h).2).2 z mem
    (mem_filter.mpr ⟨mem_univ _,(hammingDist_comm _ _).trans v⟩))

theorem sharedLists (ne : i≠j) (eq : toggle (toggle y i) j=z) (mem : z ∈ C) :
    stepsOn univ (bit H) (toggle y i)+stepsOn univ (bit H) (toggle y j) ≤
      (doubleHits C H y).card+4 := by
  have diff : z≠y := by
    intro same
    have h := Astra.Preparata.distinctSteps y ne
    rw [eq,same] at h
    simp at h
  have p := commonList (H:=H) (toggleDist y i) (show hammingDist (toggle y i) z=1 by
    rw [←eq,hammingDist_comm,toggleDist]) diff mem
  have q := commonList (H:=H) (toggleDist y j) (show hammingDist (toggle y j) z=1 by
    rw [←eq,togglesCommute y,hammingDist_comm,toggleDist]) diff mem
  have u := (card_le_card (union_subset p q)).trans (card_union_le _ _)
  rw [card_pair diff.symm] at u
  have d := oneOrTwo ((hammingDist_comm _ _).trans (toggleDist y i))
    ((hammingDist_comm _ _).trans (toggleDist y j)) ((toggleInj y).ne ne.symm)
  rw [←seenSize,←seenSize,←card_union_add_card_inter]
  have h := neighborsOverlap d H
  omega

end
end Astra.Hamming
