import V88.Orthant

/-! Compact selection with an arbitrary set of thresholds and arbitrary
finite truncations of the sums of nonnegative deficits. -/

noncomputable section

open Set

namespace V88.Selection

universe u v
variable {X : Type*} {I : Type u} {V : Type v} [TopologicalSpace X] {K : Set X}

/-- Pointwise choices for every finite weighted product suffice for a common
choice. Antitonicity is in the set of places whose deficits are charged.
The mixture hypothesis uses one point for all tests at once. -/
theorem simultaneous (a : I → Finset V → X → ℝ)
    (hk : IsCompact K)
    (hc : ∀ i J, Continuous (a i J))
    (hm : ∀ i x, x ∈ K → Antitone (fun J => a i J x))
    (mix : ∀ x ∈ K, ∀ y ∈ K, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r+s=1 →
      ∃ z ∈ K, ∀ i J, a i J z = r * a i J x + s * a i J y) :
    (∃ x ∈ K, ∀ i J, 0 ≤ a i J x) ↔
      ∀ (L : Type (max u v)) [Fintype L] (t : L → I) (k : L → ℕ) (J : Finset V),
      ∃ x ∈ K, 0 ≤ ∑ j, (k j : ℝ) * a (t j) J x := by
  classical
  constructor
  · rintro ⟨x, hx, hp⟩ L _ t k J
    exact ⟨x,hx,Finset.sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (hp _ _)⟩
  intro test
  let S : I × Finset V → Set X := fun j => {x | 0 ≤ a j.1 j.2 x}
  have closed (j : I × Finset V) : IsClosed (S j) := isClosed_le continuous_const (hc _ _)
  have fip (s : Finset (I × Finset V)) : (K ∩ ⋂ j ∈ s, S j).Nonempty := by
    let J := s.biUnion Prod.snd
    let t : s → I := fun j => j.val.1
    let g : X → s → ℝ := fun x j => a (t j) J x
    have hg : Continuous g := continuous_pi fun _ => hc _ _
    have hcv : Convex ℝ (g '' K) := by
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ r q hr hq he
      obtain ⟨z,hz,hz'⟩ := mix x hx y hy r q hr hq he
      exact ⟨z,hz,funext fun j => hz' (t j) J⟩
    have hn (k : s → ℕ) : ∃ v ∈ g '' K, 0 ≤ ∑ j, (k j : ℝ)*v j := by
      obtain ⟨x,hx,hx'⟩ := test s t k J
      exact ⟨g x,⟨x,hx,rfl⟩,hx'⟩
    obtain ⟨_,⟨x,hx,rfl⟩,hp⟩ := orthant hcv (hk.image hg) hn
    refine ⟨x,hx,mem_iInter₂.mpr ?_⟩
    intro j hj
    have hsub : j.2 ⊆ J := Finset.subset_biUnion_of_mem Prod.snd hj
    exact (hp ⟨j,hj⟩).trans (hm j.1 x hx hsub)
  obtain ⟨x,hx,hx'⟩ := hk.inter_iInter_nonempty S closed fip
  exact ⟨x,hx,fun i J => mem_iInter.mp hx' (i,J)⟩

end V88.Selection
