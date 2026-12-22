import V88.FirstCircuit

/-! Path expansion with the inactive coordinates explicitly matched. -/
namespace V88.ReverseCut
open Finset
noncomputable section

variable {X A B : Type} [Fintype X] [Fintype A] [AddCommGroup A] [Fintype B] [DecidableEq B]

def cell (e : Route X A B) (T : Box A) (c : Choice A) (x y : X) :=
  if (e x).1 = (e y).1 then gate T c.2 c.1 (e x).2 (e y).2 else 0

theorem by_state (e : Route X A B) (T : Box A) (c : Choice A) (v : X → ℝ) (x : X) :
    step e T c v x = ∑ y, cell e T c x y * v y := by
  rw [← Equiv.sum_comp e.symm (fun y => cell e T c x y * v y), Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single (e x).1]
  · simp [cell,step]
  · intro j hj
    simp [cell,Ne.symm hj]

def leg {n : ℕ} (x : X) (z : Fin n → X) : Fin (n+1) → X :=
  Fin.cons (α := fun _ => X) x z

def atPath {n : ℕ} (e : Fin n → Route X A B) (c : Fin n → Choice A) (x : X)
    (z : Fin n → X) (i : Fin n) (T : Box A) :=
  cell (e i) T (c i) (leg x z i.castSucc) (z i)

theorem path (n : ℕ) (e : Fin n → Route X A B) (T : Fin n → Box A)
    (c : Fin n → Choice A) (v : X → ℝ) (x : X) :
    run n e T c v x =
      ∑ z : Fin n → X, (∏ i, atPath e c x z i (T i))*v (leg x z (Fin.last n)) := by
  induction n generalizing x with
  | zero => simp [run,leg,Fin.last]
  | succ n ih =>
    rw [run, by_state, ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => X))
        (fun z => (∏ i, atPath e c x z i (T i))*v (leg x z (Fin.last (n+1)))),
        Fintype.sum_prod_type]
    apply sum_congr rfl
    intro y _
    rw [ih, mul_sum]
    apply sum_congr rfl
    intro z _
    rw [Fin.prod_univ_succ,← mul_assoc]
    simp [atPath,leg,Fin.tail_def,Fin.consEquiv_apply,Fin.castSucc_succ,Fin.cons_last]

end
end V88.ReverseCut
