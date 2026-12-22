import V88.Orthant

/-! Compact convex families of finite profiles. A common point along
each cycle can be tested using nonnegative integer observations. -/
namespace V88.Cycle
open Set Finset

noncomputable section
variable {J I : Type} [Fintype I] [Fintype J] (s : Equiv.Perm J)

def edge (s : Equiv.Perm J) (I : Type) :
    (J → I → ℝ) →ₗ[ℝ] (J × I → ℝ) where
  toFun x p := x p.1 p.2 - x (s.symm p.1) p.2
  map_add' x y := by funext p; simp [add_sub_add_comm]
  map_smul' t x := by funext p; simp [mul_sub]

def score (w : J × I → ℕ) (j : J) (x : I → ℝ) :=
  ∑ i, ((w (j,i):ℝ)-w (s j,i))*x i

theorem telescope (w : J × I → ℕ) (x : J → I → ℝ) :
    (∑ p : J × I, (w p:ℝ)*edge s I x p) = ∑ j, score s w j (x j) := by
  rw [Fintype.sum_prod_type]
  simp only [edge,LinearMap.coe_mk,AddHom.coe_mk,score,mul_sub,sub_mul,sum_sub_distrib]
  congr 1
  have h := Equiv.sum_comp s (fun j => ∑ i, (w (j,i):ℝ)*x (s.symm j) i)
  simpa using h.symm

omit [Fintype I] in
theorem vanish (x : J → I → ℝ) (nn : ∀ p, 0 ≤ edge s I x p) :
    ∀ j, x j = x (s j) := by
  intro j
  funext i
  have total : ∑ k, edge s I x (k,i) = 0 := by
    simp only [edge,LinearMap.coe_mk,AddHom.coe_mk,sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp s.symm (fun k => x k i)).symm
  have h := single_le_sum (s := univ) (f := fun k => edge s I x (k,i))
    (fun k _ => nn (k,i)) (mem_univ (s j))
  rw [total] at h
  have e := le_antisymm h (nn _)
  symm
  simpa [edge,sub_eq_zero] using e

theorem common {K : Set (J → I → ℝ)} (hc : Convex ℝ K) (hk : IsCompact K) :
    (∀ w : J × I → ℕ, ∃ x ∈ K, 0 ≤ ∑ j, score s w j (x j)) ↔
      ∃ x ∈ K, ∀ j, x j = x (s j) := by
  constructor
  · intro test
    have sufficient : ∀ w : J × I → ℕ, ∃ y ∈ edge s I '' K,
        0 ≤ ∑ p, (w p:ℝ)*y p := by
      intro w
      obtain ⟨x,hx,pay⟩ := test w
      exact ⟨_,mem_image_of_mem _ hx,by rwa [telescope]⟩
    obtain ⟨_,⟨x,hx,rfl⟩,le⟩ := Selection.orthant (hc.linear_image _)
      (hk.image (edge s I).continuous_of_finiteDimensional) sufficient
    exact ⟨x,hx,vanish s x le⟩
  rintro ⟨x,hx,same⟩ w
  refine ⟨x,hx,?_⟩
  rw [← telescope]
  have h (j : J) : x (s.symm j) = x j := by simpa using same (s.symm j)
  simp [edge,h]

end
end V88.Cycle
