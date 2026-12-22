import V88.WordRanks

/-!
Here the ambient space is the span of the actual rows. Testing a column
group annihilates a subspace of this span, so both strip ranks can be
handled in the same ambient space.
-/

open Finset Submodule
open scoped Classical

noncomputable section

namespace V88.Slab

variable {K I R C : Type} [Field K] [Fintype R] [Fintype C]

def space (A : Matrix R C K) := span K (Set.range A.row)

theorem space_rank (A : Matrix R C K) : Module.finrank K (space A) = A.rank := by
  rw [← A.rank_transpose, Matrix.rank_eq_finrank_span_cols]
  rfl

def vec (A : Matrix R C K) (i : R) : space A :=
  ⟨A.row i, subset_span (Set.mem_range_self i)⟩

omit [Fintype R] [Fintype C] in
theorem generate (A : Matrix R C K) : span K (Set.range (vec A)) = ⊤ := by
  apply Submodule.map_injective_of_injective (space A).subtype_injective
  rw [map_span, ← Set.range_comp, map_subtype_top]
  rfl

def rowPart (A : Matrix R C K) (f : R → I) (w : I) : Submodule K (space A) :=
  span K (Set.range fun i : {i // f i = w} => vec A i.val)

def part (A : Matrix R C K) (g : C → I) (w : I) :
    space A →ₗ[K] ({j // g j = w} → K) where
  toFun x j := x.val j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def colPart (A : Matrix R C K) (g : C → I) (w : I) := LinearMap.ker (part A g w)

theorem rows_le [DecidableEq I] (A : Matrix R C K) (f : R → I) (w : I) :
    ((A.submatrix (fun i : {i // f i = w} => i.val) id).rank : ℤ)
    ≤ h (rowPart A f w) := by
  have cmp := finrank_map_le (space A).subtype (rowPart A f w)
  unfold rowPart at cmp
  rw [map_span, ← Set.range_comp] at cmp
  rw [← space_rank]
  exact Int.ofNat_le.mpr cmp

theorem cols_le [DecidableEq I] (A : Matrix R C K) (g : C → I) (w : I) :
    ((A.submatrix id (fun j : {j // g j = w} => j.val)).rank : ℤ)
    ≤ h (⊤ : Submodule K (space A)) - h (colPart A g w) := by
  let F := part A g w
  have sub : space (A.submatrix id (fun j : {j // g j = w} => j.val)) ≤
      LinearMap.range F := by
    refine span_le.mpr (Set.range_subset_iff.mpr fun i => ?_)
    exact ⟨vec A i,rfl⟩
  have dim := F.finrank_range_add_finrank_ker
  have cmp := Submodule.finrank_mono sub
  rw [← space_rank]
  change _ ≤ h (⊤ : Submodule K (space A)) - h (LinearMap.ker F)
  simp only [h, finrank_top]
  omega

end V88.Slab
