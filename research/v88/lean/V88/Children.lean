import V88.Position

/-!
Average the child inequalities over unequal letters without divisions.
The rank lost in the inherited pairing occurs with a nonnegative multiplier.
-/

open Finset
open scoped Classical

noncomputable section

namespace V88.Slab

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

local notation "𝕊" => Submodule K V

variable [Fintype I] [Nontrivial I]

theorem deg_ge : 1 ≤ deg I := by
  have cmp : 1 < Fintype.card I := Fintype.one_lt_card_iff_nontrivial.mpr ‹Nontrivial I›
  unfold deg
  omega

theorem aggregate (X P : 𝕊) (U Q : I → 𝕊)
    (sub : ∀ i, U i ≤ X) (base : ∀ i, P ≤ Q i)
    (match0 : ∀ i, U i ≤ Q i) (zero : univ.inf U = ⊥) (top : univ.sup Q = ⊤)
    (a b : I → ℤ) (t : ℤ) (ht : 1 ≤ t)
    (each : ∀ i j, j ≠ i → a i + b j ≤ t * free (U i) (Q j) + rk (U i) (Q j)) :
    (∑ i, a i) + (∑ j, b j) ≤ deg I * t * free X P + rk X P := by
  have cell (i j : I) :
      (if j = i then 0 else a i + b j) ≤
        t * (if j = i then 0 else h (U i) + (h (⊤ : 𝕊) - h (Q j)))
        - (t-1) * rk (U i) (Q j) := by
    split
    · subst j
      simp [rk_zero (match0 i)]
    · rename_i hne
      have c := each i j hne
      unfold free cost at c
      linarith
  have sum := sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) fun j _ => cell i j)
  simp only [sum_sub_distrib, ← mul_sum, row_add] at sum
  have key := children X P U Q sub base match0 zero top
  have first := single_position X P U Q sub base match0 zero top
  have kd : 0 < deg I := lt_of_lt_of_le zero_lt_one deg_ge
  have one := mul_le_mul_of_nonneg_left first kd.le
  have many := mul_le_mul_of_nonneg_left key (sub_nonneg.mpr ht)
  apply le_of_mul_le_mul_left _ kd
  simp only [total, sum_sub_distrib] at one many
  linarith only [sum, one, many]

end V88.Slab
