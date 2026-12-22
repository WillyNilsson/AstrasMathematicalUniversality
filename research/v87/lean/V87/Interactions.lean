import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset

/-!
Switch off selected reports. The shifted price at fixed law is a
linear combination of joint entropies of intersections. Alternating
sums diagonalize this operator, including at the invisible subsets.
-/

open Finset

noncomputable section

namespace V87.Interactions

variable {J : Type} [DecidableEq J] (h : Finset J → ℝ)

def contrast (A : Finset J) := ∑ B ∈ A.powerset, (-1 : ℝ)^B.card * h B

theorem mask (A C : Finset J) :
    contrast (fun B => h (B ∩ C)) A = if A ⊆ C then contrast h A else 0 := by
  by_cases sub : A ⊆ C
  · rw [ite_eq_left sub, contrast, contrast]
    refine sum_congr rfl fun B hB => ?_
    rw [inter_eq_left.mpr ((mem_powerset.mp hB).trans sub)]
  · rw [ite_eq_right sub]
    obtain ⟨j,hj,hc⟩ := not_subset.mp sub
    rw [contrast, ← insert_erase hj, sum_powerset_insert (notMem_erase j A),
      ← sum_add_distrib]
    refine sum_eq_zero fun B hB => ?_
    have away : j ∉ B := fun hj => notMem_erase j A (mem_powerset.mp hB hj)
    have eq : insert j B ∩ C = B ∩ C := by
      ext k
      by_cases e : k = j
      · simp [e,hc]
      · simp [e]
    rw [card_insert_of_notMem away, eq, pow_succ, mul_neg_one, neg_mul, add_neg_cancel]

variable [Fintype J] (w : Finset J → ℝ)

def observe (A : Finset J) := ∑ C, w C * h (A ∩ C)

def gain (A : Finset J) := ∑ C, if A ⊆ C then w C else 0

theorem diagonal (A : Finset J) :
    contrast (observe h w) A = gain w A * contrast h A := by
  unfold contrast observe gain
  conv_lhs => simp only [mul_sum]
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun C _ => ?_
  have eq := congrArg (w C * ·) (mask h A C)
  unfold contrast at eq
  rw [mul_sum] at eq
  have move : (∑ B ∈ A.powerset, (-1 : ℝ)^B.card * (w C * h (B ∩ C))) =
      ∑ B ∈ A.powerset, w C * ((-1 : ℝ)^B.card * h (B ∩ C)) := by
    exact sum_congr rfl fun _ _ => mul_left_comm ..
  rw [move, eq]
  split <;> simp_all

theorem agree (g : Finset J → ℝ) (hw : ∀ C, 0 ≤ w C) :
    observe h w = observe g w ↔
      ∀ A, (∃ C, A ⊆ C ∧ 0 < w C) → h A = g A := by
  constructor
  · intro test A
    induction A using Finset.strongInductionOn with
    | _ A ih =>
      rintro ⟨C,hC,hpos⟩
      have positive : 0 < gain w A := by
        refine lt_of_lt_of_le hpos ?_
        have le := single_le_sum (s := univ) (f := fun T => if A ⊆ T then w T else 0)
          (fun T _ => by split; exact hw _; exact le_rfl) (mem_univ C)
        rw [ite_eq_left hC] at le
        exact le
      have eq := congrArg (fun t => contrast t A) test
      change contrast (observe h w) A = contrast (observe g w) A at eq
      rw [diagonal, diagonal] at eq
      have same := mul_left_cancel₀ positive.ne' eq
      unfold contrast at same
      have ha : A ∈ A.powerset := mem_powerset.mpr (Subset.refl _)
      rw [← add_sum_erase _ _ ha, ← add_sum_erase _ (fun B => (-1:ℝ)^B.card * g B) ha] at same
      have rest : (∑ B ∈ A.powerset.erase A, (-1 : ℝ)^B.card * h B) =
          ∑ B ∈ A.powerset.erase A, (-1 : ℝ)^B.card * g B := by
        refine sum_congr rfl fun B hB => ?_
        obtain ⟨n,hs⟩ := mem_erase.mp hB
        have sub := mem_powerset.mp hs
        rw [ih B (Finset.ssubset_iff_subset_ne.mpr ⟨sub,n⟩) ⟨C, sub.trans hC, hpos⟩]
      rw [rest] at same
      exact mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (add_right_cancel same)
  · intro eq
    funext A
    refine sum_congr rfl fun C _ => ?_
    rcases (hw C).eq_or_lt with h0|hp
    · simp [← h0]
    · rw [eq _ ⟨C, inter_subset_right, hp⟩]

end V87.Interactions
