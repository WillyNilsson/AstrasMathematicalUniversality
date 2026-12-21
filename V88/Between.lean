import V88.Excess

/-!
Dimension sums for subspaces of a common interval. One new subspace
contributes a precise lower bound on both directed distances together.
-/

open Finset
open scoped Classical

noncomputable section

namespace V88.Slab

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

local notation "𝕊" => Submodule K V

theorem meet_bound (s : Finset I) (P : I → 𝕊) {A : 𝕊}
    (ne : s.Nonempty) (sub : ∀ i ∈ s, P i ≤ A) :
    ∑ i ∈ s, h (P i) ≤ h (s.inf P) + ((s.card : ℤ) - 1) * h A := by
  induction s using Finset.induction_on with
  | empty => simp at ne
  | @insert i s hi ih =>
    have h1 := sub i (mem_insert_self i s)
    by_cases sn : s.Nonempty
    · have h2 := ih sn (fun j hj => sub j (mem_insert_of_mem hj))
      have h3 : s.inf P ≤ A := by
        obtain ⟨j,hj⟩ := sn
        exact (Finset.inf_le hj).trans (sub j (mem_insert_of_mem hj))
      rw [sum_insert hi, inf_insert, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      linarith [modular (P i) (s.inf P), monotone (sup_le h1 h3)]
    · have e := Finset.not_nonempty_iff_eq_empty.mp sn
      subst s
      simp

omit [FiniteDimensional K V] in
theorem join_add (s : Finset I) (ne : s.Nonempty) (P : I → 𝕊) (A : 𝕊) :
    (s.sup fun i => P i ⊔ A) = s.sup P ⊔ A := by
  refine le_antisymm (Finset.sup_le fun i hi => sup_le_sup (Finset.le_sup hi) le_rfl) ?_
  obtain ⟨j,hj⟩ := ne
  refine sup_le (Finset.sup_le fun i hi => ?_) ?_
  · exact le_sup_left.trans (Finset.le_sup (f := fun i => P i ⊔ A) hi)
  · exact le_sup_right.trans (Finset.le_sup (f := fun i => P i ⊔ A) hj)

omit [FiniteDimensional K V] in
theorem meet_cut (s : Finset I) (ne : s.Nonempty) (P : I → 𝕊) (A : 𝕊) :
    (s.inf fun i => P i ⊓ A) = s.inf P ⊓ A := by
  refine le_antisymm ?_ (Finset.le_inf fun i hi => inf_le_inf (Finset.inf_le hi) le_rfl)
  obtain ⟨j,hj⟩ := ne
  refine le_inf (Finset.le_inf fun i hi => ?_) ?_
  · exact (Finset.inf_le hi).trans inf_le_left
  · exact (Finset.inf_le hj).trans inf_le_right

theorem outgoing (s : Finset I) (ne : s.Nonempty) (P : I → 𝕊) (A : 𝕊) :
    h (s.sup P ⊔ A) - h A + ((s.card : ℤ)-1)*(h (s.inf P ⊔ A) - h A)
    ≤ ∑ i ∈ s, rk (P i) A := by
  have cmp := join_bound s (fun i => P i ⊔ A) ne
    (fun i hi => sup_le_sup (Finset.inf_le (f := P) hi) (le_refl A))
  rw [join_add s ne] at cmp
  simp only [rk_eq, sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

theorem incoming (s : Finset I) (ne : s.Nonempty) (P : I → 𝕊) (A : 𝕊) :
    h A - h (s.inf P ⊓ A) + ((s.card : ℤ)-1)*(h A - h (s.sup P ⊓ A))
    ≤ ∑ i ∈ s, rk A (P i) := by
  have cmp := meet_bound s (fun i => P i ⊓ A) ne
    (fun i hi => inf_le_inf (Finset.le_sup (f := P) hi) (le_refl A))
  rw [meet_cut s ne] at cmp
  simp only [rk, inf_comm A, sum_sub_distrib, sum_const, nsmul_eq_mul]
  linarith

end V88.Slab
