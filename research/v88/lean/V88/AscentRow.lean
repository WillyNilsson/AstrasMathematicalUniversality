import V88.Trace

/-! A short row must vanish on the desired array whenever it kills
the candidate. Replacing a single coordinate in a tensor product
needs a budget determined only by the other entries in that product. -/
namespace V88.Ascent
open Finset
noncomputable section

variable {X I R : Type} [Fintype X] [Fintype I] [NormedCommRing R]

def sees (B : ℝ) (u D : X → R) : Prop :=
  ∀ h : X → R, (∀ x, ‖h x‖ ≤ B) → h ⬝ᵥ u = 0 → h ⬝ᵥ D = 0

def tensor (f : I → X → R) (v : I → X) := ∏ i, f i (v i)

variable [DecidableEq X] [DecidableEq I]

def pull (i : I) (h : (I → X) → R) (f : I → X → R) (x : X) :=
  ∑ v : I → X, if v i = x then h v * ∏ j ∈ univ.erase i, f j (v j) else 0

theorem contraction (i : I) (h : (I → X) → R) (f g : I → X → R)
    (same : ∀ j, j ≠ i → f j = g j) :
    pull i h f ⬝ᵥ g i = h ⬝ᵥ tensor g := by
  simp only [pull,dotProduct,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_eq_single (v i)]
  · have eq : (∏ j ∈ univ.erase i, f j (v j)) = ∏ j ∈ univ.erase i, g j (v j) :=
      prod_congr rfl fun j hj => by rw [same j (mem_erase.mp hj).1]
    simp only [ite_true,eq,mul_assoc,prod_erase_mul _ _ (mem_univ i),tensor]
  · intro j _ ne
    simp [Ne.symm ne]
  · simp

theorem pulled_bound [NormOneClass R] (i : I)
    {h : (I → X) → R} {f : I → X → R} {B M : ℝ} (hb : 0 ≤ B) (hm : 1 ≤ M)
    (hh : ∀ v, ‖h v‖ ≤ B) (hf : ∀ j, j ≠ i → ∀ x, ‖f j x‖ ≤ M) (x : X) :
    ‖pull i h f x‖ ≤ Fintype.card (I → X) * (B * M^(Fintype.card I)) := by
  have pm : 0 ≤ M := by linarith
  unfold pull
  refine (norm_sum_le_of_le _ (n := fun _ => B * M^(Fintype.card I)) ?_).trans (by simp)
  intro v _
  split_ifs
  · apply (norm_mul_le _ _).trans
    apply mul_le_mul (hh _) _ (norm_nonneg _) hb
    apply (Finset.norm_prod_le _ _).trans
    calc _ ≤ ∏ _j ∈ univ.erase i, M := prod_le_prod₀ (fun _ _ => norm_nonneg _)
            fun j hj => hf j (mem_erase.mp hj).1 _
         _ ≤ _ := by
            rw [prod_const]
            exact pow_le_pow_right₀ hm (card_le_univ _)
  · rw [norm_zero]
    positivity

end
end V88.Ascent
