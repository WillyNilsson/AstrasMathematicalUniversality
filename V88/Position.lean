import V88.Debt

/-!
One letter position in the rank-sum inequality. P is the annihilator
of the current column space. U and Q are respectively the row spaces
and column annihilators of its children.
-/

open Finset
open scoped Classical

noncomputable section

namespace V88.Slab

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

local notation "𝕊" => Submodule K V

def cost (X P : 𝕊) := h X + (h (⊤ : 𝕊) - h P)

def free (X P : 𝕊) := cost X P - rk X P

variable [Fintype I] [Nonempty I]

def total (U Q : I → 𝕊) := (∑ i, h (U i)) + ∑ j, (h (⊤ : 𝕊) - h (Q j))

omit [FiniteDimensional K V] [Nonempty I] in
theorem total_eq {U Q : I → 𝕊} (top : univ.sup Q = ⊤) :
    total U Q = (∑ i, h (U i)) + deg I * h (⊤ : 𝕊) - excess univ Q := by
  simp only [total, excess, top, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, deg]
  ring

theorem single_position (X P : 𝕊) (U Q : I → 𝕊)
    (sub : ∀ i, U i ≤ X) (base : ∀ i, P ≤ Q i)
    (match0 : ∀ i, U i ≤ Q i) (zero : univ.inf U = ⊥) (top : univ.sup Q = ⊤) :
    total U Q ≤ deg I * free X P + rk X P := by
  have cmp := excess_le univ (P := fun i => U i ⊔ P)
    (Q := Q) (fun i => sup_le (match0 i) (base i))
  have small := cut_sum U zero (X ⊓ P)
  have cut (i : I) : U i ⊓ (X ⊓ P) = U i ⊓ P := by
    rw [← inf_assoc, inf_eq_left.mpr (sub i)]
  simp only [cut] at small
  have eq (i : I) : h (U i ⊔ P) = h (U i) + h P - h (U i ⊓ P) := by
    linarith [modular (U i) P]
  have wide := monotone (show (univ.sup fun i => U i ⊔ P) ≤ X ⊔ P from
      Finset.sup_le fun i _ => sup_le_sup (sub i) le_rfl)
  unfold excess at cmp
  simp only [eq, sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_univ] at cmp
  rw [total_eq top]
  unfold free cost rk deg excess
  unfold deg at small
  linarith only [small, wide, cmp, modular X P]

theorem enlargement (X P : 𝕊) (Q : I → 𝕊) (base : ∀ i, P ≤ Q i) :
    excess univ (fun i => X ⊓ Q i) + deg I * (h P - h (X ⊓ P)) ≤ excess univ Q := by
  let A (i : I) := X ⊓ Q i
  have cmp := excess_le univ (P := fun i => A i ⊔ P)
    (Q := Q) (fun i => sup_le inf_le_right (base i))
  have cut (i : I) : A i ⊓ P = X ⊓ P := by
    unfold A
    rw [inf_assoc, inf_eq_right.mpr (base i)]
  have sumcut : univ.sup A ⊓ P = X ⊓ P := by
    obtain ⟨i⟩ := ‹Nonempty I›
    apply le_antisymm (inf_le_inf (Finset.sup_le (fun _ _ => inf_le_left)) le_rfl)
    rw [← cut i]
    exact inf_le_inf (Finset.le_sup (mem_univ i)) le_rfl
  have eq (i : I) : h (A i ⊔ P) = h (A i) + h P - h (X ⊓ P) := by
    rw [← cut i]
    linarith [modular (A i) P]
  have e := modular (univ.sup A) P
  rw [sumcut] at e
  change excess univ A + _ ≤ _
  unfold excess at cmp ⊢
  rw [join_add univ univ_nonempty] at cmp
  simp only [eq, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at cmp
  unfold deg
  linarith only [cmp, e]

theorem children (X P : 𝕊) (U Q : I → 𝕊)
    (sub : ∀ i, U i ≤ X) (base : ∀ i, P ≤ Q i)
    (match0 : ∀ i, U i ≤ Q i) (zero : univ.inf U = ⊥) (top : univ.sup Q = ⊤) :
    deg I * (total U Q - deg I * free X P) ≤ ∑ i, ∑ j, rk (U i) (Q j) := by
  have low := loss_sum U (fun i => X ⊓ Q i) zero (fun i => le_inf (sub i) (match0 i))
  have same (i j : I) : rk (U i) (X ⊓ Q j) = rk (U i) (Q j) := by
    simp only [rk, ← inf_assoc, inf_eq_left.mpr (sub i)]
  simp only [same] at low
  refine le_trans (mul_le_mul_of_nonneg_left ?_
    (show 0 ≤ deg I from sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := I)))) low
  rw [total_eq top]
  unfold free cost rk
  linarith only [enlargement X P Q base]

end V88.Slab
