import V88.WireGap
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations

/-! A polynomial array on the leaves of a binary tree. Every degree
counts the number of copies of the error array, before any contraction. -/
namespace V88.Tile
open Finset Polynomial
noncomputable section

def Block (I : Type) : ℕ → Type
  | 0 => I
  | n+1 => Block I n × Block I n

variable {I A : Type} [CommRing A]

def word (U E : I → A) : (h : ℕ) → Block I h → A[X]
  | 0 => fun x => C (U x) + C (E x) * X
  | h+1 => fun x => word U E h x.1 * word U E h x.2

def body (U : I → A) : (h : ℕ) → Block I h → A
  | 0 => U
  | h+1 => fun x => body U h x.1 * body U h x.2

def term (U E : I → A) (h j : ℕ) : Block I h → A :=
  fun x => (word U E h x).coeff j

def cut (U E : I → A) (h k : ℕ) : Block I h → A :=
  ∑ j ∈ range (k+1), term U E h j

def join {h : ℕ} (a b : Block I h → A) : Block I (h+1) → A :=
  fun x => a x.1 * b x.2

theorem full (U E : I → A) (h : ℕ) (x : Block I h) :
    (word U E h x).eval 1 = body (U+E) h x := by
  induction h with
  | zero => simp [word,body]; rfl
  | succ h ih => simp only [word,body,eval_mul,ih]

theorem size (U E : I → A) (h : ℕ) (x : Block I h) :
    (word U E h x).natDegree ≤ 2^h := by
  induction h with
  | zero =>
    rw [word,pow_zero]
    apply (natDegree_add_le _ _).trans
    exact max_le (by simp) (natDegree_mul_le.trans (by simpa using
      (natDegree_X_le (R := A))))
  | succ h ih =>
    rw [word,pow_succ,mul_two]
    exact natDegree_mul_le.trans (add_le_add (ih _) (ih _))

theorem vanish (U E : I → A) (h j : ℕ) (p : 2^h < j) : term U E h j = 0 := by
  funext x
  exact coeff_eq_zero_of_natDegree_lt ((size U E h x).trans_lt p)

theorem split (U E : I → A) (h j : ℕ) :
    term U E (h+1) j = ∑ z ∈ antidiagonal j,
      join (term U E h z.1) (term U E h z.2) := by
  funext x
  simp only [term,word,coeff_mul,Finset.sum_apply,join]

end
end V88.Tile
