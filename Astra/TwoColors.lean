module

public import Astra.Compact
public import Astra.Palette
public import Astra.CoreClass

/-!
# Using an existing core flip as a repair coordinate

An exact-two coloring on l+1 bits punctures to a coloring on l bits
in which every color occurs at distance one or two. When the repair
uses just one bit, the other step switches between the two Gray targets.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Astra.Preparata
open scoped Classical
noncomputable section

variable {l n : ℕ} {A B : Type}

def SeesTwo (f : Word n → A) : Prop :=
  ∀ x a, ∃ y, hammingDist x y = 2 ∧ f y = a

def TwoColors (n : ℕ) (A : Type) : Prop :=
  ∃ f : Word n → A, SeesTwo f

def SeesAdjacent (f : Word n → A) : Prop :=
  ∀ x a, ∃ y, (hammingDist x y = 1 ∨ hammingDist x y = 2) ∧ f y = a

theorem TwoColors.map [Fintype A] [Fintype B] [Nonempty B] (h : TwoColors n A)
    (le : Fintype.card B ≤ Fintype.card A) : TwoColors n B := by
  obtain ⟨f,seen⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let g := Function.invFun e
  have inv : Function.LeftInverse g e := Function.leftInverse_invFun e.injective
  refine ⟨g ∘ f,?_⟩
  intro x a
  obtain ⟨y,d,cl⟩ := seen x (e a)
  exact ⟨y,d,(congrArg g cl).trans (inv a)⟩

theorem TwoColors.adjacent (h : TwoColors (l+1) A) :
    ∃ f : Word l → A, SeesAdjacent f := by
  obtain ⟨f,seen⟩ := h
  let g := fun x : Word l => extendBit (parity x) x
  refine ⟨fun x => f (g x),?_⟩
  intro x a
  obtain ⟨y,d,cl⟩ := seen (g x) a
  have zero : parity y = 0 := by
    rw [parityDiff (g x) y,d]
    simp only [g,parityExtend,CharTwo.add_self_eq_zero,zero_add]
    decide
  have eq : g (puncture y) = y := by
    have e : y = extendBit (y 0) (puncture y) := by
      funext i;cases i using Fin.cases <;> rfl
    have p := congrArg parity e
    rw [zero,parityExtend] at p
    have a1 : ∀ a b : ZMod 2, 0=a+b → b=a := by decide
    unfold g
    rw [a1 _ _ p]
    exact e.symm
  have hh := distancePuncture (g x) y
  simp only [d,g,punctureExtend] at hh
  refine ⟨puncture y,?_,by simp only [eq,cl]⟩
  split_ifs at hh <;> omega

theorem columnColors [AddCommGroup A] [Module (ZMod 2) A] (c : Fin n → A)
    (full : ∀ a, ∃ i j, i ≠ j ∧ c i+c j=a) : TwoColors n A := by
  refine ⟨syndrome c,?_⟩
  intro x a
  obtain ⟨i,j,ne,e⟩ := full (a-syndrome c x)
  exact ⟨_,distinctSteps x ne,by rw [linearColors,linearColors,add_assoc,e,add_sub_cancel]⟩

theorem tableColors : TwoColors 41 (Word 9) :=
  columnColors (binaryColumns 9 Reserve.columns) (certifiedPairs 9 Reserve.columns Reserve.rows Reserve.checked)

theorem oneToggle {x y : Word n} (d : hammingDist x y=1) :
    ∃ i, toggle x i = y := by
  have c := hits_count (· = 0) x y
  rw [d] at c
  have pos : 0 < hits (· = 0) x y := by norm_num at c;omega
  obtain ⟨i,h⟩ := card_pos.mp pos
  simp only [mem_filter,mem_univ,true_and] at h
  exact ⟨i,hammingDist_eq_zero.mp h⟩

theorem twoToggles {x y : Word n} (d : hammingDist x y=2) :
    ∃ i j, i ≠ j ∧ toggle (toggle x i) j = y := by
  have c := hits_count (· = 1) x y
  rw [d] at c
  have pos : 0 < hits (· = 1) x y := by norm_num at c;omega
  obtain ⟨i,h⟩ := card_pos.mp pos
  simp only [mem_filter,mem_univ,true_and] at h
  obtain ⟨j,e⟩ := oneToggle (h : hammingDist (toggle x i) y = 1)
  refine ⟨i,j,?_,e⟩
  rintro rfl
  rw [toggleTwice] at e
  simp [e] at d

end
end Astra.Hamming
