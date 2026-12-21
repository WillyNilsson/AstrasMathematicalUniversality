import V88.Strips

/-!
For support on unequal strings, the sum of all row and column strip
ranks is at most (degree + 1) times the matrix rank. A strip includes
every row (or column) with a specified label. Repetition is unrestricted.
-/

open Finset Submodule
open scoped Classical

noncomputable section

namespace V88.Slab

variable {K I R C : Type} [Field K] [Fintype R] [Fintype C]

variable [Fintype I] [Nontrivial I] {n : ℕ}

def Avoids (A : Matrix R C K) (f : R → Word I n) (g : C → Word I n) : Prop :=
  ∀ i j t, f i t = g j t → A i j = 0

def kernelAt (A : Matrix R C K) (g : C → Word I n) (t : Fin n) (i : I) :=
  colPart A (fun j => g j t) i

variable {A : Matrix R C K} {f : R → Word I n} {g : C → Word I n}

omit [Fintype R] [Fintype C] [Fintype I] [Nontrivial I] in
theorem Avoids.vanish (ok : Avoids A f g) (i : R) (t : Fin n) :
    vec A i ∈ kernelAt A g t (f i t) := by
  apply LinearMap.mem_ker.mpr
  funext j
  exact ok i j.val t j.property.symm

omit [Fintype R] [Fintype C] [Nontrivial I] in
theorem Avoids.cover (ok : Avoids A f g) (t : Fin n) :
    univ.sup (kernelAt A g t) = ⊤ := by
  apply top_le_iff.mp
  rw [← generate A]
  refine span_le.mpr (Set.range_subset_iff.mpr fun i => ?_)
  exact (Finset.le_sup (f := kernelAt A g t) (mem_univ (f i t))) (ok.vanish i t)

omit [Fintype R] [Fintype C] [Nontrivial I] in
theorem separate (A : Matrix R C K) (g : C → Word I n) (t : Fin n) :
    univ.inf (kernelAt A g t) = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  apply Subtype.ext
  funext j
  have m := (Finset.inf_le (f := kernelAt A g t) (mem_univ (g j t))) hv
  exact congrFun (LinearMap.mem_ker.mp m) ⟨j,rfl⟩

omit [Fintype R] [Fintype C] [Fintype I] [Nontrivial I] in
theorem Avoids.left (ok : Avoids A f g) (w : Word I n) (t : Fin n) :
    rowPart A f w ≤ kernelAt A g t (w t) := by
  refine span_le.mpr (Set.range_subset_iff.mpr fun i => ?_)
  obtain ⟨i,rfl⟩ := i
  exact ok.vanish i t

omit [Fintype R] [Fintype C] [Fintype I] [Nontrivial I] in
theorem right (A : Matrix R C K) (g : C → Word I n) (w : Word I n) (t : Fin n) :
    kernelAt A g t (w t) ≤ colPart A g w := by
  intro v hv
  apply LinearMap.mem_ker.mpr
  funext j
  exact congrFun (LinearMap.mem_ker.mp hv) ⟨j.val,congrFun j.property t⟩

theorem rank_sum (ok : Avoids A f g) :
    (∑ w, (A.submatrix (fun i : {i // f i = w} => i.val) id).rank) +
      (∑ w, (A.submatrix id (fun j : {j // g j = w} => j.val)).rank) ≤
      ((Fintype.card I - 1)^n + 1) * A.rank := by
  have cmp := full_bound n (kernelAt A g) (kernelAt A g) (fun _ _ => le_rfl)
    (separate A g) ok.cover (rowPart A f) (colPart A g) ok.left (right A g)
  rw [space_rank] at cmp
  have val := (add_le_add (sum_le_sum (s := univ) (fun w _ => rows_le A f w))
    (sum_le_sum (s := univ) (fun w _ => cols_le A g w))).trans cmp
  have pos : 1 ≤ Fintype.card I := Fintype.card_pos
  unfold deg at val
  rw [← Nat.cast_one (R := ℤ), ← Nat.cast_sub pos] at val
  exact_mod_cast val

end V88.Slab
