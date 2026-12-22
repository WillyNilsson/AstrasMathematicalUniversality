import V88.DemandRank
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-! Shrink one demand to a single vector, preserving every rank
condition, and iterate. No assumption on the size of the field. -/
namespace V88.Demand
open Finset Module
noncomputable section

variable (K : Type) [Field K] {V ι : Type} [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype ι] {A : ι → Set V}

theorem shrink [DecidableEq ι] (h : full K A) (i : ι) :
    ∃ v ∈ A i, full K (Function.update A i {v}) := by
  obtain ⟨s,hi,hs,hm⟩ := largest K h i
  have hex : ∃ v ∈ A i, v ∉ space K A s := by
    by_contra! hno
    have le : space K A (insert i s) ≤ space K A s := by
      refine space_le K fun j hj v hv => ?_
      rcases mem_insert.mp hj with rfl|hj
      · exact hno v hv
      exact in_space K hj hv
    have he := (h (insert i s)).trans (Submodule.finrank_mono le)
    rw [hs,card_insert_of_notMem hi] at he
    omega
  obtain ⟨v,hv,hv'⟩ := hex
  refine ⟨v,hv,?_⟩
  let B := Function.update A i ({v} : Set V)
  have he (j : ι) (hj : j ≠ i) : B j = A j := Function.update_of_ne hj _ _
  intro t
  change t.card ≤ finrank K (space K B t)
  by_cases hit : i ∈ t
  · have hsub : space K A (t.erase i) ≤ space K B t :=
      include_space K (erase_subset i t) fun j hj => by rw [he j (mem_erase.mp hj).1]
    have hk := card_erase_add_one hit
    have ha := h (t.erase i)
    rcases ha.eq_or_lt with hh|hh
    · have hsm := hm _ (notMem_erase i t) hh.symm
      have hlt : space K A (t.erase i) < space K B t := by
        refine lt_of_le_not_ge hsub fun hb => hv' (inc K A hsm (hb ?_))
        exact in_space K hit (by simp [B])
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    have := hh.trans_le (Submodule.finrank_mono hsub)
    omega
  apply (h t).trans
  apply Submodule.finrank_mono
  apply include_space K (Subset.refl _)
  intro j hj
  rw [he j (by rintro rfl; exact hit hj)]

theorem singleton_choice (h : full K A) (s : Finset ι) :
    ∃ B : ι → Set V, full K B ∧ (∀ i, B i ⊆ A i) ∧
      ∀ i ∈ s, ∃ v, B i = {v} := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨A,h,fun _ => Set.Subset.rfl,by simp⟩
  | @insert i t hi ih =>
    obtain ⟨B,hb,hs,hc⟩ := ih
    obtain ⟨v,hv,hv'⟩ := shrink K hb i
    refine ⟨_,hv',?_,?_⟩
    · intro j
      by_cases hj : j = i
      · subst j
        rw [Function.update_self]
        exact Set.singleton_subset_iff.mpr (hs _ hv)
      rw [Function.update_of_ne hj]
      exact hs j
    intro j hj
    rcases mem_insert.mp hj with rfl|hjt
    · exact ⟨v,Function.update_self ..⟩
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hjt))]
    exact hc _ hjt

theorem rado (h : full K A) :
    ∃ b : ι → V, (∀ i, b i ∈ A i) ∧ LinearIndependent K b := by
  classical
  obtain ⟨B,hb,hs,hc⟩ := singleton_choice K h univ
  choose b hh using (fun i => hc i (mem_univ i))
  refine ⟨b,fun i => hs i (by simp [hh]),?_⟩
  have he : space K B univ = Submodule.span K (Set.range b) := by
    unfold space
    congr 1
    ext x
    simp [hh,Set.mem_range,eq_comm]
  have hr := hb univ
  rw [he,card_univ] at hr
  exact linearIndependent_iff_card_eq_finrank_span.mpr
    (le_antisymm hr (finrank_range_le_card b))

end
end V88.Demand
