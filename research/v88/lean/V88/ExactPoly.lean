import V88.ExactRead
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval

/-! A polynomial per column. Terms for incompatible readings are
annihilated, and every diagonal entry is positive. -/
namespace V88.ExactSupport
open Finset MvPolynomial
open scoped Classical
noncomputable section

variable {S P : Type} [Fintype S] [Fintype P]

def form (b r : S → ℝ) : MvPolynomial S ℝ :=
  C 1 + ∑ i, C (-(r i * b i)) * X i

def test (a b r : S → ℝ) := ∑ i, r i * (a i*b i)

theorem at_form (a b r : S → ℝ) : eval a (form b r) = 1 - test a b r := by
  simp only [form,test,map_add,eval_C,map_sum,map_mul,eval_X,sub_eq_add_neg,← Finset.sum_neg_distrib]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem form_degree (b r : S → ℝ) (i : S) : degreeOf i (form b r) ≤ 1 := by
  classical
  apply (degreeOf_add_le _ _ _).trans
  rw [degreeOf_C]
  refine max_le (by decide) ((degreeOf_sum_le _ _ _).trans (Finset.sup_le ?_))
  intro j _
  apply (degreeOf_C_mul_le _ _ _).trans
  rw [degreeOf_X]
  split <;> decide

def bad (a b : S → ℝ) (r : P → S → ℝ) : Finset P :=
  univ.filter (fun p => test a b (r p) ≠ 1)

def mask (a b : S → ℝ) (r : P → S → ℝ) : MvPolynomial S ℝ :=
  (∏ p ∈ bad a b r, form b (r p))^2

theorem diagonal (a b : S → ℝ) (r : P → S → ℝ) : 0 < eval a (mask a b r) := by
  rw [mask,map_pow,map_prod]
  apply sq_pos_of_ne_zero
  apply Finset.prod_ne_zero_iff.mpr
  intro p hp
  rw [at_form]
  exact sub_ne_zero.mpr (Ne.symm (Finset.mem_filter.mp hp).2)

theorem positive_entry (u a b : S → ℝ) (r : P → S → ℝ) :
    0 ≤ eval u (mask a b r) := by
  rw [mask,map_pow]
  exact sq_nonneg _

theorem transfer (u a b : S → ℝ) (r : P → S → ℝ) (p : P)
    (hu : test u b (r p) = 1) (hm : eval u (mask a b r) ≠ 0) : test a b (r p) = 1 := by
  by_contra hb
  have hp : p ∈ bad a b r := Finset.mem_filter.mpr ⟨mem_univ _,hb⟩
  apply hm
  rw [mask,map_pow,map_prod,Finset.prod_eq_zero hp (by rw [at_form,hu,sub_self])]
  norm_num

theorem mask_degree (a b : S → ℝ) (r : P → S → ℝ) (p : P)
    (hp : test a b (r p) = 1) (i : S) :
    degreeOf i (mask a b r) < 2 * Fintype.card P := by
  have hs : (bad a b r).card < Fintype.card P := by
    rw [← Finset.card_univ]
    refine Finset.card_lt_card ⟨Finset.subset_univ _,fun h => ?_⟩
    exact (Finset.mem_filter.mp (h (mem_univ p))).2 hp
  apply (degreeOf_pow_le _ _ _).trans_lt
  apply Nat.mul_lt_mul_of_pos_left _ (by decide)
  apply (degreeOf_prod_le _ _ _).trans_lt
  apply lt_of_le_of_lt _ hs
  simpa using (Finset.sum_le_sum (s := bad a b r) fun j _ => form_degree b (r j) i)

end
end V88.ExactSupport
