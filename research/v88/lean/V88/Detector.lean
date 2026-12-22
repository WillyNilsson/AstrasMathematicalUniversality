import V88.Network
import Mathlib.Tactic.FinCases

/-!
The integral local detector in the six-pair argument. A whole product of
determinants is a signed indicator. The final theorem gives one common
surviving difference set for a group of shifts.
-/

open Finset

namespace V88.Detector

abbrev Color := Fin 3

def vector (i : Color) : ℤ × ℤ :=
  if i = 0 then (1,0) else if i = 1 then (0,1) else (1,1)

def move (a : ℤ × ℤ) := (-a.2, a.1 - a.2)

def cycle (d : Color) (a : ℤ × ℤ) :=
  if d = 0 then a else if d = 1 then move a else move (move a)

def det (a b : ℤ × ℤ) := a.1*b.2-a.2*b.1

def read (i j d : Color) := det (vector i) (cycle d (vector j))

theorem bilinear (d : Color) (a b : ℤ × ℤ) :
    det a (cycle d b) =
      det (1,0) (cycle d (1,0))*a.1*b.1 + det (1,0) (cycle d (0,1))*a.1*b.2 +
      det (0,1) (cycle d (1,0))*a.2*b.1 + det (0,1) (cycle d (0,1))*a.2*b.2 := by
  fin_cases d <;> norm_num [det, cycle, move] <;> ring

theorem single (i j d : Color) :
    read i j d ^ 2 = if i-j = d then 0 else 1 := by
  fin_cases i <;> fin_cases j <;> fin_cases d <;> decide

variable {ι : Type} [Fintype ι]

def test (i j d : ι → Color) := ∏ t, read (i t) (j t) (d t)

def allowed (e : ι → Color) := ∀ t, e t ≠ 0

open scoped Classical in
theorem indicator (i j d : ι → Color) :
    test i j d ^ 2 = if allowed (i-j-d) then 1 else 0 := by
  classical
  unfold test
  rw [← prod_pow]
  by_cases h : allowed (i-j-d)
  · rw [ite_eq_left h]
    exact prod_eq_one fun t _ => by
      rw [single, ite_eq_right (sub_ne_zero.1 (h t))]
  · rw [ite_eq_right h]
    unfold allowed at h
    push Not at h
    obtain ⟨t, ht⟩ := h
    exact prod_eq_zero (mem_univ t) (by rw [single, ite_eq_left (sub_eq_zero.1 ht)])

open scoped Classical in
theorem unique (H : AddSubgroup (ι → Color)) (i j : ι → Color)
    (d b : H) (h : allowed (i-j-d.val))
    (alone : ∀ a : H, allowed (i-j-d.val+a.val) → a = 0) :
    test i j b.val ^ 2 = if b = d then 1 else 0 := by
  classical
  rw [indicator]
  have iff : allowed (i-j-b.val) ↔ b = d := by
    refine ⟨fun hb => ?_, fun e => e.symm ▸ h⟩
    have e : d-b = 0 := alone (d-b) (by
      rw [AddSubgroup.coe_sub, sub_add_sub_cancel]
      exact hb)
    exact (sub_eq_zero.1 e).symm
  simp only [iff]

end V88.Detector
