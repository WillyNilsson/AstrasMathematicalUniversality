import V88.WalshMove
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Two signed row permutations of the order-four Walsh matrix
sum to twice the identity. -/
namespace V88.Relabel
open Finset
noncomputable section

abbrev Bit := ZMod 2
abbrev Pair := Bit × Bit

def eps (b : Bit) : ℂ := if b = 0 then 1 else -1
def four (x y : Pair) : ℂ := eps (x.1*y.1+x.2*y.2)
def sg (x : Pair) : ℂ := if x = 0 then 1 else -1

theorem eps_add (b c : Bit) : eps (b+c) = eps b * eps c := by
  by_cases hb : b = 0
  · simp [hb,eps]
  by_cases hc : c = 0
  · simp [hc,eps]
  have he : ∀ a b : Bit, a ≠ 0 → b ≠ 0 → a = b := by decide
  rw [he b c hb hc,CharTwo.add_self_eq_zero]
  simp [eps,hc]

theorem four_add (x y z : Pair) : four x (y+z) = four x y * four x z := by
  rw [four,four,four,← eps_add]
  congr 1
  simp only [Prod.fst_add,Prod.snd_add]
  ring

def shear (t : Bool) : Pair → Pair :=
  if t then fun x => (x.1+x.2,x.2) else fun x => (x.1,x.1+x.2)

theorem twice (t : Bool) (x : Pair) : shear t (shear t x) = x := by
  cases t <;> simp [shear,add_assoc,← add_assoc x.1 x.1,CharTwo.add_self_eq_zero]

theorem sg_square (x : Pair) : (sg x)^2 = 1 := by
  unfold sg
  split <;> norm_num

def step (t : Bool) : Term Pair where
  row := ⟨shear t,shear t,twice t,twice t⟩
  left x := if t then sg x else 1
  right x := if t then 1 else sg x
  left_sq x := by cases t <;> simp [sg_square]
  right_sq x := by cases t <;> simp [sg_square]

theorem little (x y : Pair) :
    (∑ t, (step t).eval four x y) = if x = y then 2 else 0 := by
  rcases x with ⟨a,b⟩
  rcases y with ⟨c,d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp +decide [Term.eval,step,sg,shear,four,eps] <;> norm_num

end
end V88.Relabel
