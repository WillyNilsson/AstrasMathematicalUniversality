import V88.Orthant

/-! Signed separation from integer tests on a compact convex set. -/
namespace V88.Cycle
open Set Finset

noncomputable section
variable {I : Type} [Fintype I]

def signs (I : Type) : (I → ℝ) →ₗ[ℝ] (Bool × I → ℝ) where
  toFun x p := if p.1 then x p.2 else -x p.2
  map_add' x y := by
    funext p
    rcases p with ⟨_|_,i⟩ <;> simp [add_comm]
  map_smul' t x := by
    funext p
    rcases p with ⟨_|_,i⟩ <;> simp

theorem signed {K : Set (I → ℝ)} (hc : Convex ℝ K) (hk : IsCompact K)
    (test : ∀ u v : I → ℕ, ∃ x ∈ K, 0 ≤ ∑ i, ((u i:ℝ)-v i)*x i) : (0 : I → ℝ) ∈ K := by
  have h : ∀ a : Bool × I → ℕ, ∃ y ∈ signs I '' K, 0 ≤ ∑ i, (a i:ℝ)*y i := by
    intro a
    obtain ⟨x,hx,pay⟩ := test (fun i => a (true,i)) (fun i => a (false,i))
    refine ⟨signs I x,mem_image_of_mem _ hx,?_⟩
    rw [Fintype.sum_prod_type,Fintype.sum_bool]
    simp only [sub_mul,sum_sub_distrib,sub_nonneg] at pay
    simpa [signs] using pay
  obtain ⟨_,⟨x,hx,rfl⟩,le⟩ := Selection.orthant (hc.linear_image _)
    (hk.image (signs I).continuous_of_finiteDimensional) h
  have hz : x = 0 := by
    funext i
    have l := le (true,i)
    have r := le (false,i)
    simp [signs] at l r
    exact le_antisymm r l
  exact hz ▸ hx

def contrast (I : Type) : ((I → ℝ) × (I → ℝ)) →ₗ[ℝ] (I → ℝ) where
  toFun p := p.1 - p.2
  map_add' x y := by simp [add_sub_add_comm]
  map_smul' t x := by simp [smul_sub]

theorem pair {A B : Set (I → ℝ)} (ca : Convex ℝ A) (cb : Convex ℝ B)
    (ka : IsCompact A) (kb : IsCompact B) :
    (∀ u v : I → ℕ, ∃ x ∈ A, ∃ y ∈ B, 0 ≤ ∑ i, ((u i:ℝ)-v i)*(x i-y i)) ↔
      (A ∩ B).Nonempty := by
  constructor
  · intro test
    have mem : (0 : I → ℝ) ∈ contrast I '' (A ×ˢ B) := by
      apply signed ((ca.prod cb).linear_image _) ((ka.prod kb).image
        (contrast I).continuous_of_finiteDimensional)
      intro u v
      obtain ⟨x,hx,y,hy,le⟩ := test u v
      exact ⟨contrast I (x,y),mem_image_of_mem _ ⟨hx,hy⟩,le⟩
    obtain ⟨⟨x,y⟩,⟨hx,hy⟩,h⟩ := mem
    change x-y = 0 at h
    obtain rfl := sub_eq_zero.mp h
    exact ⟨x,hx,hy⟩
  rintro ⟨x,hx,hy⟩ u v
  exact ⟨x,hx,x,hy,by simp⟩

end
end V88.Cycle
