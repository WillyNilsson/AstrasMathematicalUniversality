import V88.Between

/-!
Directed dimension losses over a finite list dominate its whole range
times one less than the list length. The sum includes both orders.
-/

open Finset
open scoped Classical

noncomputable section

namespace V88.Slab

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

local notation "𝕊" => Submodule K V

def pairSum (s : Finset I) (P : I → 𝕊) := ∑ i ∈ s, ∑ j ∈ s, rk (P i) (P j)

omit [FiniteDimensional K V] in
theorem pair_insert (s : Finset I) (P : I → 𝕊) {i : I} (hi : i ∉ s) :
    pairSum (insert i s) P =
      pairSum s P + (∑ j ∈ s, rk (P j) (P i)) + ∑ j ∈ s, rk (P i) (P j) := by
  simp only [pairSum, sum_insert hi, rk_self, zero_add, sum_add_distrib]
  ring

theorem distances (s : Finset I) (P : I → 𝕊) (ne : s.Nonempty) :
    ((s.card : ℤ)-1) * (h (s.sup P) - h (s.inf P)) ≤ pairSum s P := by
  induction s using Finset.induction_on with
  | empty => simp at ne
  | @insert i s hi ih =>
    by_cases sn : s.Nonempty
    · have a := outgoing s sn P (P i)
      have b := incoming s sn P (P i)
      have lo : h (s.inf P ⊔ P i) - h (P i) = h (s.inf P) - h (s.inf P ⊓ P i) := by
        linarith [modular (s.inf P) (P i)]
      have up : h (P i) - h (s.sup P ⊓ P i) = h (s.sup P ⊔ P i) - h (s.sup P) := by
        linarith [modular (s.sup P) (P i)]
      rw [lo] at a
      rw [up] at b
      rw [pair_insert s P hi, sup_insert, inf_insert, sup_comm (P i), inf_comm (P i),
        card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
      linarith only [a,b,ih sn]
    · have e := Finset.not_nonempty_iff_eq_empty.mp sn
      subst s
      simp [pairSum]

/- Useful form for summing the off-diagonal terms without division. -/
variable [Fintype I]

def deg (I : Type) [Fintype I] : ℤ := (Fintype.card I : ℤ)-1

theorem off_row (i : I) (f : I → ℤ) :
    (∑ j, if j = i then 0 else f j) = (∑ j, f j) - f i := by
  calc
    _ = ∑ j, (f j - if j = i then f j else 0) := by
      refine sum_congr rfl ?_
      intro j _
      split <;> simp
    _ = _ := by simp [sum_sub_distrib]

theorem row_add (f g : I → ℤ) :
    (∑ i, ∑ j, if j = i then 0 else f i + g j)
      = deg I * ((∑ i, f i)+(∑ j, g j)) := by
  simp only [off_row, sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ,
    ← mul_sum, deg]
  ring

end V88.Slab
