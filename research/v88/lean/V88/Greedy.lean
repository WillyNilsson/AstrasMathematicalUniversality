import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max

/-! A single independent sublist recovers every upper rank, including
all ties. It also supplies each omitted vector by same-or-better ones. -/

noncomputable section
namespace V88.Readings

open Finset Submodule
open scoped Classical

variable {ι V : Type} (K : Type) [Field K] [AddCommGroup V] [Module K V]
  (v : ι → V) (w : ι → ℝ)

def columns (s : Finset ι) : Submodule K V := span K (v '' (s : Set ι))

def best (s b : Finset ι) : Prop :=
  b ⊆ s ∧ LinearIndepOn K v (b : Set ι) ∧
  ∀ i ∈ s, v i ∈ columns K v (b.filter fun j => w i ≤ w j)

theorem inside {s : Finset ι} {i : ι} (h : i ∈ s) : v i ∈ columns K v s :=
  subset_span (Set.mem_image_of_mem v h)

theorem larger {s t : Finset ι} (h : s ⊆ t) : columns K v s ≤ columns K v t :=
  span_mono (Set.image_mono h)

theorem greedy (s : Finset ι) : ∃ b, best K v w s b := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h|h
    · subst s
      exact ⟨∅, Subset.rfl, by simp, by simp⟩
    obtain ⟨i,hi,least⟩ := s.exists_min_image w h
    obtain ⟨b,hb,lin,gen⟩ := ih (s.erase i) (erase_ssubset hi)
    have bs := hb.trans (erase_subset i s)
    by_cases keep : v i ∈ columns K v b
    · refine ⟨b,bs,lin,?_⟩
      intro j hj
      by_cases ji : j = i
      · subst j
        rwa [filter_true_of_mem (fun z hz => least z (bs hz))]
      exact gen j (mem_erase.mpr ⟨ji,hj⟩)
    refine ⟨insert i b, insert_subset hi bs, ?_, ?_⟩
    · rw [coe_insert]
      exact lin.insert keep
    intro j hj
    by_cases ji : j = i
    · subst j
      exact inside K v (mem_filter.mpr ⟨mem_insert_self _ _, le_rfl⟩)
    apply larger K v _ (gen j (mem_erase.mpr ⟨ji,hj⟩))
    exact filter_subset_filter _ (subset_insert _ _)

theorem thresholds {s b : Finset ι} (h : best K v w s b) (t : ℝ) :
    columns K v (s.filter fun i => t < w i) =
    columns K v (b.filter fun i => t < w i) := by
  refine le_antisymm ?_ (larger K v (filter_subset_filter _ h.1))
  apply span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  obtain ⟨his,hwi⟩ := mem_filter.mp hi
  apply larger K v _ (h.2.2 i his)
  intro j hj
  obtain ⟨hjb,hwj⟩ := mem_filter.mp hj
  exact mem_filter.mpr ⟨hjb, hwi.trans_le hwj⟩

theorem col_count {s : Finset ι} (h : LinearIndepOn K v (s : Set ι)) :
    Module.finrank K (columns K v s) = s.card := by
  unfold columns
  rw [Set.image_eq_range, finrank_span_eq_card h.linearIndependent]
  exact Fintype.card_coe s

theorem rank_at {s b : Finset ι} (h : best K v w s b) (t : ℝ) :
    Module.finrank K (columns K v (s.filter fun i => t < w i)) =
    (b.filter fun i => t < w i).card := by
  rw [thresholds K v w h]
  exact col_count K v (h.2.1.mono (filter_subset _ _))

end V88.Readings
