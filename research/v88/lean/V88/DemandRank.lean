import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Finset.Powerset

/-! The largest tight set of requests avoiding a fixed index.
This is the rank step of the linear Hall (Rado) theorem. -/

namespace V88.Demand
open Finset Module
noncomputable section

variable (K : Type) [Field K] {V ι : Type} [AddCommGroup V] [Module K V]

def space (A : ι → Set V) (s : Finset ι) : Submodule K V :=
  Submodule.span K (⋃ i ∈ s, A i)

def full (A : ι → Set V) : Prop :=
  ∀ s : Finset ι, s.card ≤ finrank K (space K A s)

variable {A B : ι → Set V} {s t : Finset ι}

lemma in_space {i : ι} (hi : i ∈ s) {v : V} (hv : v ∈ A i) : v ∈ space K A s :=
  Submodule.subset_span (Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨hi,hv⟩⟩)

lemma space_le {W : Submodule K V} (h : ∀ i ∈ s, ∀ v ∈ A i, v ∈ W) :
    space K A s ≤ W := by
  apply Submodule.span_le.mpr
  intro v hv
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hv
  obtain ⟨hs,hv⟩ := Set.mem_iUnion.mp hi
  exact h i hs v hv

lemma include_space (h : s ⊆ t) (ha : ∀ i ∈ s, A i ⊆ B i) :
    space K A s ≤ space K B t :=
  space_le K fun i hi _ hv => in_space K (h hi) (ha i hi hv)

lemma inc (A : ι → Set V) (h : s ⊆ t) : space K A s ≤ space K A t :=
  include_space K h fun _ _ => Set.Subset.rfl

variable [FiniteDimensional K V] [DecidableEq ι]

theorem tight_union (h : full K A)
    (hs : finrank K (space K A s) = s.card)
    (ht : finrank K (space K A t) = t.card) :
    finrank K (space K A (s ∪ t)) = (s ∪ t).card := by
  have hh : space K A (s ∪ t) ≤ space K A s ⊔ space K A t := by
    refine space_le K fun i hi x hx => ?_
    rcases mem_union.mp hi with hi|hi
    · exact (le_sup_left : space K A s ≤ space K A s ⊔ space K A t)
        (in_space K hi hx)
    · exact (le_sup_right : space K A t ≤ space K A s ⊔ space K A t)
        (in_space K hi hx)
  have he : space K A (s ∩ t) ≤ space K A s ⊓ space K A t :=
    le_inf (inc K A inter_subset_left) (inc K A inter_subset_right)
  have key := Submodule.finrank_sup_add_finrank_inf_eq (space K A s) (space K A t)
  have q := Submodule.finrank_mono hh
  have r := Submodule.finrank_mono he
  have := h (s ∩ t)
  have := h (s ∪ t)
  have e := card_union_add_card_inter s t
  omega

variable [Fintype ι]

theorem largest (h : full K A) (i : ι) :
    ∃ s : Finset ι, i ∉ s ∧ finrank K (space K A s) = s.card ∧
      ∀ t : Finset ι, i ∉ t → finrank K (space K A t) = t.card → t ⊆ s := by
  classical
  let T := univ.powerset.filter fun s : Finset ι =>
    i ∉ s ∧ finrank K (space K A s) = s.card
  have ok (s : Finset ι) : s ∈ T ↔ i ∉ s ∧ finrank K (space K A s) = s.card := by
    simp [T]
  have ez : space K A ∅ = ⊥ := le_bot_iff.mp (space_le K fun _ h => (notMem_empty _ h).elim)
  have ne : T.Nonempty := ⟨∅, (ok _).mpr (by simp [ez])⟩
  obtain ⟨s,hs,hmax⟩ := T.exists_max_image card ne
  obtain ⟨hi,hr⟩ := (ok _).mp hs
  refine ⟨s,hi,hr,fun t hit ht => ?_⟩
  have e := hmax (s ∪ t) ((ok _).mpr ⟨by simp [hi,hit],tight_union K h hr ht⟩)
  have he := eq_of_subset_of_card_le (subset_union_left (s₁ := s) (s₂ := t)) e
  exact he.symm ▸ (subset_union_right : t ⊆ s ∪ t)

end
end V88.Demand
