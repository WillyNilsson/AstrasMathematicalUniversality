import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.Ring

/-! Binary forms on the chart x₀=1. The coefficient below is the rational
parameter m. At integer m the subspace has basis 1, X, ..., X^m. -/

noncomputable section

open Polynomial

namespace V88.Fusion

abbrev Form := ℚ[X]
abbrev Pair := Bool → Form

def small (m : ℕ) (g : Form) := ∀ n : ℕ, m < n → g.coeff n = 0

def diff (m : ℚ) (i : Bool) (g : Form) : Form :=
  if i then derivative g else C m * g - X * derivative g

def entry (m u : ℚ) (i j : Bool) (g : Form) : Form :=
  (if i = j then C u * g else 0) + (if j then X else 1) * diff m i g

def grad (m : ℚ) (g : Form) : Pair := fun k => diff (m+1) k g

def curl (m : ℚ) (f : Pair) : Form :=
  diff m false (f true) - diff m true (f false)

def join (f : Pair) : Form := f false + X * f true

def skew (g : Form) : Pair := fun i => if i then g else -(X * g)

/-- A single auxiliary entry, acting on the second factor. -/
def aux (s : ℚ) (i j : Bool) (f : Pair) (k : Bool) : Form :=
  (if i = j then C s * f k else 0) + (if k = j then f i else 0)

/-- Ordered multiplication on the horizontal index. The second operator
has parameter u+m and acts on the auxiliary vertical index. -/
def star (m u : ℚ) (i j : Bool) (f : Pair) (k : Bool) : Form :=
  entry m u i false (aux (u+m) false j f k) +
  entry m u i true (aux (u+m) true j f k)

theorem grad_join (m : ℚ) (g : Form) :
    join (grad m g) = C (m+1) * g := by
  simp [join, grad, diff]

theorem curl_skew (m : ℚ) (g : Form) :
    curl m (skew g) = C (m+1) * g := by
  simp [curl, skew, diff, derivative_mul]
  ring

theorem curl_grad (m : ℚ) (g : Form) : curl m (grad m g) = 0 := by
  simp [curl, grad, diff, derivative_mul]
  ring

theorem join_skew (g : Form) : join (skew g) = 0 := by
  simp [join, skew]

theorem split (m : ℚ) (f : Pair) (k : Bool) :
    grad m (join f) k + skew (curl m f) k = C (m+1) * f k := by
  cases k <;> simp [join, grad, curl, skew, diff, derivative_mul] <;> ring

end V88.Fusion
