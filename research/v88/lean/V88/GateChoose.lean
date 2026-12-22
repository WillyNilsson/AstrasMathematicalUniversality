import V88.GateWires
import Mathlib.Topology.Compactness.Compact

/-! Full stability selects one maximizer in any compact representing
family. No linearity of the maximum is assumed in advance. -/
namespace V88.Gate
open Finset Set

variable {M X : Type*} [CommMonoid M] [TopologicalSpace X]
  (P : M → ℝ) (G D : M → ℕ → M) {a : ℝ} (pos : 0 < a) (h : Data P G D)
  {K : Set X} (kc : IsCompact K) (f : X → M → ℝ)
  (hc : ∀ i, Continuous fun x => f x i)
  (ha : ∀ x ∈ K, ∀ i j, f x (i*j) = f x i+f x j)
  (le : ∀ x ∈ K, ∀ i, f x i ≤ P i)
  (mx : ∀ i, ∃ x ∈ K, f x i = P i)

include pos h kc hc ha le mx in
theorem single :
    (∀ z, stable P G D a z) ↔ ∃ x ∈ K, f x = P := by
  classical
  rw [all_iff P G D pos h]
  constructor
  · intro Hp
    let V := fun i => {x | f x i = P i}
    have closed (i : M) : IsClosed (V i) := isClosed_eq (hc i) continuous_const
    have common (s : Finset M) : (K ∩ ⋂ i ∈ s, V i).Nonempty := by
      obtain ⟨x,hx,e⟩ := mx (∏ i ∈ s, i)
      refine ⟨x,hx,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun hi => ?_⟩
      change f x i = P i
      rw [← Finset.prod_erase_mul _ _ hi,ha x hx,Hp] at e
      exact le_antisymm (le x hx i) (by linarith [le x hx (∏ j ∈ s.erase i, j)])
    obtain ⟨x,hx,all⟩ := kc.inter_iInter_nonempty V closed common
    exact ⟨x,hx,funext (fun i => Set.mem_iInter.mp all i)⟩
  rintro ⟨x,hx,rfl⟩
  exact ha x hx

theorem regret {x y z p q : ℝ} (le : p+q ≤ z) :
    (x+y-z)/2 ≤ x-p ∨ (x+y-z)/2 ≤ y-q := by
  by_contra! h
  linarith

end V88.Gate
