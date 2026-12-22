/-
Reversible tables. Two homomorphic observations have rectangular
support components. No associativity is assumed. The first observation
can be the entire prefix of the list of records.
-/
import Mathlib.Logic.Function.Basic

namespace V87.Latin

structure Table (X : Type) where
  op : X → X → X
  left : ∀ a, Function.Bijective (op a)
  right : ∀ b, Function.Bijective (fun a => op a b)

variable {X Y Z : Type} (P : Table X) (Q : Table Y) (R : Table Z)

noncomputable def Table.solveL (a b : X) := Classical.choose ((P.left a).2 b)
noncomputable def Table.solveR (a b : X) := Classical.choose ((P.right b).2 a)

@[simp] theorem Table.mul_L (a b : X) : P.op a (P.solveL a b) = b :=
  Classical.choose_spec ((P.left a).2 b)

@[simp] theorem Table.R_mul (a b : X) : P.op (P.solveR a b) b = a :=
  Classical.choose_spec ((P.right b).2 a)

theorem Table.turn (d : X) : Function.Bijective fun a => P.solveL a d := by
  constructor
  · intro a b eq
    apply (P.right (P.solveL b d)).1
    change P.op a (P.solveL b d) = P.op b (P.solveL b d)
    exact (congrArg (P.op a) eq.symm).trans ((P.mul_L a d).trans (P.mul_L b d).symm)
  · intro x
    exact ⟨P.solveR d x, (P.left _).1 ((P.mul_L _ _).trans (P.R_mul _ _).symm)⟩

noncomputable def Table.join (x y z : X) :=
  P.op (P.solveR x (P.solveL y y)) (P.solveL y z)

@[simp] theorem Table.join_left (x y : X) : P.join x y y = x := P.R_mul ..

@[simp] theorem Table.join_right (x y : X) : P.join x x y = y := by
  have eq : P.solveR x (P.solveL x x) = x :=
    (P.right _).1 ((P.R_mul _ _).trans (P.mul_L _ _).symm)
  rw [Table.join, eq, Table.mul_L]

def Preserves (f : X → Y) : Prop := ∀ a b, f (P.op a b) = Q.op (f a) (f b)

variable {P Q R}

theorem maps_join {f : X → Y} (h : Preserves P Q f) (x y z : X) :
    f (P.join x y z) = Q.join (f x) (f y) (f z) := by
  have left (a b : X) : f (P.solveL a b) = Q.solveL (f a) (f b) := by
    apply (Q.left _).1
    rw [← h, Table.mul_L, Table.mul_L]
  have right (a b : X) : f (P.solveR a b) = Q.solveR (f a) (f b) := by
    apply (Q.right (f b)).1
    change Q.op _ _ = Q.op _ _
    rw [← h, Table.R_mul, Table.R_mul]
  rw [Table.join, h, right, left, left, Table.join]

theorem rectangle {f : X → Y} {g : X → Z}
    (hf : Preserves P Q f) (hg : Preserves P R g) {x y z : X}
    (same : g x = g y) (common : f y = f z) :
    ∃ t, f t = f x ∧ g t = g z := by
  refine ⟨P.join x y z, ?_, ?_⟩
  · rw [maps_join hf, common, Table.join_left]
  · rw [maps_join hg, same, Table.join_right]

end V87.Latin
