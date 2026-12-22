import V88.Distances

/-!
Only the dimension increase outside the common intersection can be
lost on an off-diagonal pair. Sum that increase over all pairs.
-/

open Finset
open scoped Classical

noncomputable section

namespace V88.Slab

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

local notation "𝕊" => Submodule K V

variable [Fintype I] [Nonempty I]

theorem cut_sum (U : I → 𝕊) (zero : univ.inf U = ⊥) (T : 𝕊) :
    (∑ i, h (U i ⊓ T)) ≤ deg I * h T := by
  have cmp := meet_bound univ (fun i => U i ⊓ T) univ_nonempty (fun _ _ => inf_le_right)
  rw [meet_cut univ univ_nonempty, zero, bot_inf_eq, card_univ] at cmp
  have bot : h (⊥ : 𝕊) = 0 := by simp [h]
  simpa only [bot, zero_add, deg] using cmp

theorem single_loss {U P T Q : 𝕊} (sub : U ≤ P) (inP : T ≤ P) (inQ : T ≤ Q) :
    rk P Q - (h P - h (U ⊔ T)) ≤ rk U Q := by
  have e : rk (U ⊔ T) Q = rk U Q := by
    rw [rk_eq, rk_eq, sup_assoc, sup_eq_right.mpr inQ]
  rw [← e]
  have cmp := monotone (inf_le_inf (sup_le sub inP) (le_refl Q))
  unfold rk
  linarith

theorem loss_sum (U P : I → 𝕊) (zero : univ.inf U = ⊥) (sub : ∀ i, U i ≤ P i) :
    deg I * ((∑ i, h (U i)) - excess univ P)
      ≤ ∑ i, ∑ j, rk (U i) (P j) := by
  let T := univ.inf P
  let e (i : I) := h (P i) - h (U i ⊔ T)
  have he : (∑ i, e i) ≤ (∑ i, h (P i)) - (∑ i, h (U i)) - h T := by
    have eq (i : I) : e i = h (P i) - h (U i) - h T + h (U i ⊓ T) := by
      unfold e
      linarith [modular (U i) T]
    simp only [eq, sum_add_distrib, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]
    have cmp := cut_sum U zero T
    unfold deg at cmp
    linarith
  have row (i : I) :
      (∑ j, rk (P i) (P j)) - deg I * e i ≤ ∑ j, rk (U i) (P j) := by
    have all (j : I) :
        rk (P i) (P j) - (if j = i then 0 else e i) ≤ rk (U i) (P j) := by
      split
      · subst j
        simp [rk_zero (sub i)]
      · exact single_loss (sub i) (Finset.inf_le (mem_univ i)) (Finset.inf_le (mem_univ j))
    have step := sum_le_sum (s := univ) (fun j _ => all j)
    rw [sum_sub_distrib, off_row i (fun _ => e i), sum_const, card_univ, nsmul_eq_mul,
      ← sub_one_mul] at step
    exact step
  have step := sum_le_sum (s := univ) (fun i _ => row i)
  rw [sum_sub_distrib, ← mul_sum] at step
  have dist : deg I * (h (univ.sup P) - h T) ≤ ∑ i, ∑ j, rk (P i) (P j) :=
    distances univ P univ_nonempty
  have ge : 0 ≤ deg I := sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := I))
  unfold excess
  linarith only [step, dist, mul_le_mul_of_nonneg_left he ge]

end V88.Slab
