import V88.LiftFuse

/-! Compactness upgrades a pointwise lower envelope to one
globally dominated choice, without convexity of the family. -/
namespace V88.LiftOrder
open Finset Set
noncomputable section

variable {X I : Type*} [Nonempty X] {f : X → ℝ} {g : I → X → ℝ} (a : Fuse f g)

include a
theorem finite {J : Type*} {U : J → Set I} (s : Finset J)
    (test : ∀ j, fails f g (U j)) : fails f g (⋃ j ∈ s, U j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨x⟩ := ‹Nonempty X›
    exact ⟨x,f x+1,by linarith, by simp⟩
  | insert j s _ ih =>
    rw [show (⋃ k ∈ insert j s, U k) = U j ∪ ⋃ k ∈ s, U k by
      ext i
      simp]
    exact combine a (test j) ih

theorem separate [TopologicalSpace I] {K : Set I} (hk : IsCompact K)
    (cts : ∀ x, Continuous (fun i => g i x))
    (bad : ∀ i ∈ K, ∃ x, f x < g i x) : fails f g K := by
  let J := {r : X × ℝ // f r.1 < r.2}
  let U : J → Set I := fun j => {i | j.1.2 < g i j.1.1}
  have cover : K ⊆ ⋃ j, U j := by
    intro i hi
    obtain ⟨x,hx⟩ := bad i hi
    obtain ⟨r,l,u⟩ := exists_between hx
    exact mem_iUnion.mpr ⟨⟨(x,r),l⟩,u⟩
  obtain ⟨s,hs⟩ := hk.elim_finite_subcover U
    (fun j => isOpen_lt continuous_const (cts j.1.1)) cover
  obtain ⟨x,t,hx,ht⟩ := finite a (U := U) s
    (fun j => ⟨j.1.1,j.1.2,j.2,fun _ h => le_of_lt h⟩)
  exact ⟨x,t,hx,fun i hi => ht i (hs hi)⟩

theorem below [TopologicalSpace I] {K : Set I} (hk : IsCompact K)
    (cts : ∀ x, Continuous (fun i => g i x)) :
    (∃ i ∈ K, ∀ x, g i x ≤ f x) ↔ ∀ x, ∃ i ∈ K, g i x ≤ f x := by
  constructor
  · rintro ⟨i,hi,h⟩ x
    exact ⟨i,hi,h x⟩
  intro uses
  by_contra! h
  obtain ⟨x,t,lt,gt⟩ := separate a hk cts h
  obtain ⟨i,hi,le⟩ := uses x
  exact lt.not_ge ((gt i hi).trans le)

end
end V88.LiftOrder
