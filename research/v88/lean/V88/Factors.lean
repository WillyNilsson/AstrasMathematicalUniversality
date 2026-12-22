import V88.Frame

/-!
Recover both independent families. For any active column the row vectors
span exactly its target rows with the specified endpoint lines.
-/

open Finset Submodule
open Fintype (card)
open scoped Classical

noncomputable section

namespace V88.Join

variable {K Z I R S : Type} [Field K] [AddCommGroup Z] [Module K Z]
    {row : S → I → R} {z : S → I → I → Z}
    {p : S → I → R → Z} {q : S → I → S → K}
    [Fintype I] [Fintype S]

theorem factors (edges : ∀ s, Function.Injective (row s))
    (nz : ∀ s i, LinearIndependent K (z s i)) (fit : Fits row z p q) (v : S) (j : I) :
    LinearIndependent K (p v) ∧ LinearIndependent K (q v) := by
  let A : (R → Z) →ₗ[K] (S → R → Z) :=
    { toFun := fun f s => q v j s • f
      map_add' := by intros; ext; simp [smul_add]
      map_smul' := by intro c f; funext s; exact smul_comm _ _ _ }
  let B : (S → K) →ₗ[K] (S → R → Z) :=
    { toFun := fun f s => f s • p v j
      map_add' := by intros; ext; simp [add_smul]
      map_smul' := by intros; ext; simp [mul_smul] }
  refine ⟨LinearIndependent.of_comp A ?_, LinearIndependent.of_comp B ?_⟩
  · exact (saturate edges nz fit).comp (fun i : I => (v,i,j))
      (by intro i l eq; simpa using eq)
  · exact (saturate edges nz fit).comp (fun y : I => (v,j,y))
      (by intro i l eq; simpa using eq)

omit [Fintype I] [Fintype S] in
theorem project {y : I} {f : S → R → Z}
    (m : f ∈ span K (Set.range (label row z y))) (s : S) :
    f s ∈ span K (Set.range (entry row z s y)) := by
  induction m using span_induction with
  | mem u hu =>
    obtain ⟨⟨t,i⟩, rfl⟩ := hu
    by_cases h : s = t
    · subst t
      simpa [label] using mem K (entry row z s y) i
    · simp [label, h]
  | zero => simp
  | add _ _ _ _ ha hb => exact add_mem ha hb
  | smul a _ _ ha => exact Submodule.smul_mem _ a ha

theorem active (edges : ∀ s, Function.Injective (row s))
    (nz : ∀ s i, LinearIndependent K (z s i)) (fit : Fits row z p q)
    {v s : S} {y : I} (ne : q v y s ≠ 0) :
    span K (Set.range (p v)) = span K (Set.range (entry row z s y)) := by
  refine (exchange _ _ (factors edges nz fit v y).1 le_rfl ?_).2.symm
  intro i
  apply (smul_mem_iff _ ne).mp
  have m := mem K (raw p q y) (v,i)
  rw [reverse_span edges nz fit y] at m
  exact project m s

end V88.Join
