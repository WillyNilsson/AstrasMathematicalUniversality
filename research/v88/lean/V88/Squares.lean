import V88.Tail

/-!
Sharp graph control. A disjoint union of equal complete squares works,
over every field, using only additions on the three indices.
-/

open Finset
open scoped Classical

noncomputable section

namespace V88.Join.Squares

variable {H I : Type} [AddCommGroup H] [AddCommGroup I]

abbrev Pair (H I : Type) := (H × I) × I

/-- Component and index inside a component. -/
def row (s : H × I) (i : I) := (s.1,i)

def delta (e : Pair H I) : Pair H I ≃ Pair H I where
  toFun b := ((e.1.1 - b.1.1, e.2 - b.2), e.1.2 - b.1.2)
  invFun a := ((e.1.1 - a.1.1, e.1.2 - a.2), e.2 - a.1.2)
  left_inv := by intro b; simp
  right_inv := by intro a; simp

variable (K : Type) [Field K]

def maps : Tail K (Pair H I → K) (Pair H I → K) (H × I) (H × I) I (H × I) Unit where
  A := LinearMap.id
  c a b e := if a = delta e b then 1 else 0
  q x v y s := if s = (x.1 + v.1, y + v.2) then 1 else 0
  weight x b _ r := if r = (x.1 + b.1.1, x.2 + b.2) then 1 else 0
  final b _ := Pi.single b 1

def update (e : Pair H I) := LinearEquiv.funCongrLeft K K (delta e)

theorem works [Fintype H] [Fintype I] :
    (maps K).Output (row : H × I → I → H × I)
      (fun e => (update K e).toLinearMap) := by
  intro u e s r
  funext b
  simp only [maps, Fintype.sum_unique, LinearMap.id_apply]
  unfold Pair at *
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite_zero,
    mul_one, sum_ite_eq, mem_univ, ite_true]
  rw [Finset.sum_eq_single (delta e b)]
  · have hh : (delta e b).1.1 + b.1.1 = e.1.1 := sub_add_cancel _ _
    have hi : (delta e b).1.2 + b.2 = e.2 := sub_add_cancel _ _
    have hj : (delta e b).2 + b.1.2 = e.1.2 := sub_add_cancel _ _
    simp only [hh, hi, hj, Prod.mk.eta, ite_true]
    by_cases hs : s = e.1 <;> by_cases hr : r = row e.1 e.2 <;>
      simp only [← show row e.1 e.2 = (e.1.1,e.2) from rfl, hs, hr, and_self,
        and_false, false_and, ite_true, ite_false, Pi.zero_apply]
    rfl
  · intro a _ ha
    simp [ha]
  · simp

end V88.Join.Squares
