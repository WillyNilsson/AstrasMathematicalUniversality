/-
The Vandermonde estimate follows the ball bound in Guillaume Baud
(@Norm90732), crediting Anatolii Horodnyk. See NOTICE.md.
-/
module

public import Astra.Transfer
public import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Counting bounds for the binary cube
-/
@[expose] public section

namespace Astra.Hamming
open Finset
noncomputable section

def volume (n r : ℕ) := ∑ j ∈ range (r+1), n.choose j

variable {n r : ℕ}

theorem sphere_le_ball (n r : ℕ) : n.choose r ≤ volume n r :=
  single_le_sum (f:=fun i => n.choose i) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))

theorem volumeBound (n r : ℕ) : r.factorial * volume n r ≤ (n+r)^r := by
  have hv : volume n r ≤ (n+r).choose r := by
    rw [volume,Nat.add_choose_eq,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_le_sum
    intro k _
    exact Nat.le_mul_of_pos_right _ (Nat.choose_pos (Nat.sub_le _ _))
  exact (Nat.mul_le_mul_left _ hv).trans (by
    rw [←Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _)

def difference (y x : Word n) : Finset (Fin n) := univ.filter (fun i => x i ≠ y i)

theorem binary (y x z : ZMod 2) (h : x ≠ y ↔ z ≠ y) : x = z := by
  revert y x z; decide

theorem differenceInj (y : Word n) : Function.Injective (difference y) := by
  intro x z eq
  funext i
  apply binary (y i)
  simpa [difference] using congrArg (fun s : Finset (Fin n) => i ∈ s) eq

theorem countingBound {C : Finset (Word n)} (D : Finset (Finset (Fin n)))
    (cov : ∀ x : Word n, ∃ y ∈ C, difference y x ∈ D) :
    2^n ≤ C.card * D.card := by
  let U := fun y : Word n => univ.filter fun x => difference y x ∈ D
  have sub : univ ⊆ C.biUnion U := by
    intro x _
    obtain ⟨y,hy,hx⟩ := cov x
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨mem_univ _,hx⟩⟩
  have one (y) : (U y).card ≤ D.card :=
    card_le_card_of_injOn (difference y) (fun _ h => (mem_filter.mp h).2)
      (differenceInj y).injOn
  rw [←wordCard,←card_univ]
  exact (card_le_card sub).trans ((card_biUnion_le).trans
    ((sum_le_sum (fun y _ => one y)).trans_eq (by simp)))

theorem exactLower {C : Finset (Word n)} (h : Exact r C) :
    2^n ≤ C.card * n.choose r := by
  let D := (univ : Finset (Fin n)).powersetCard r
  have sz : D.card = n.choose r := by simp [D]
  rw [←sz]
  apply countingBound
  intro x
  obtain ⟨y,hy,d⟩ := h x
  exact ⟨y,hy,mem_powersetCard.mpr ⟨subset_univ _,d⟩⟩

theorem ballLower {C : Finset (Word n)} (h : Covers r C) :
    2^n ≤ C.card * volume n r := by
  let D := (range (r+1)).biUnion fun i => (univ : Finset (Fin n)).powersetCard i
  have sz : D.card ≤ volume n r := card_biUnion_le.trans_eq (by simp [volume])
  apply le_trans _ (Nat.mul_le_mul_left C.card sz)
  apply countingBound
  intro x
  obtain ⟨y,hy,d⟩ := h x
  exact ⟨y,hy,mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le d),
    mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩⟩

/-- Least size satisfying the given covering condition. In the exact case
n < r has no feasible size and the natural infimum convention gives zero.
All asymptotic uses take place where feasibility has been proved. -/
def minimumSize (n : ℕ) (p : Finset (Word n) → Prop) : ℕ :=
  sInf {m : ℕ | ∃ C : Finset (Word n), p C ∧ C.card = m}

theorem minimum_le {p : Finset (Word n) → Prop} {C} (h : p C) :
    minimumSize n p ≤ C.card :=
  Nat.sInf_le (s:={m : ℕ | ∃ C : Finset (Word n), p C ∧ C.card = m}) ⟨C,h,rfl⟩

theorem minimum_attained {p : Finset (Word n) → Prop} {C} (h : p C) :
    ∃ B, p B ∧ B.card = minimumSize n p :=
  Nat.sInf_mem (s:={m : ℕ | ∃ C : Finset (Word n), p C ∧ C.card = m}) ⟨C.card,C,h,rfl⟩

end
end Astra.Hamming
