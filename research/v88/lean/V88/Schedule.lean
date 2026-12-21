import V88.SplitDigits
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! Sweeping at a check with two-way ports. Compute all tile words as
a feed-forward circuit, using the two strict dependencies, then fill
the other outputs. No assumption of acyclicity on the undirected graph. -/

namespace V88.Ports

/-- A message arriving from another tile has traversed a check.
The predecessor's offset i at the check has lower projection than j. -/
theorem earlier {o p i j : ℝ}
    (seam : p+i = o+j) (lt : i < j) : o < p := by
  linarith

variable {I X : Type*} [Inhabited X] (F : I → (I → X) → X) (rank : I → ℕ)

def depends : Prop :=
  ∀ (i : I) (x y : I → X), (∀ j, rank j < rank i → x j = y j) → F i x = F i y

def run : ℕ → I → X
  | 0 => fun _ => default
  | n+1 => fun i => F i (run n)

theorem stable (h : depends F rank) (n k : ℕ) (i : I) (hi : rank i < n) :
    run F n i = run F (n+k) i := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [Nat.succ_add, run, run]
    exact h i _ _ fun j hj => ih j (by omega)

theorem unique (h : depends F rank) : ∃! x : I → X, ∀ i, x i = F i x := by
  let x : I → X := fun i => run F (rank i+1) i
  have hx (i : I) : x i = F i x := by
    change F i (run F (rank i)) = F i x
    apply h
    intro j hj
    have e := stable F rank h (rank j+1) (rank i-(rank j+1)) j (by omega)
    rw [Nat.add_sub_of_le hj] at e
    exact e.symm
  refine ⟨x,hx,?_⟩
  intro y hy
  have he (n : ℕ) (i : I) (hi : rank i < n) : y i = x i := by
    induction n generalizing i with
    | zero => omega
    | succ n ih =>
      rw [hy i, hx i]
      exact h i _ _ fun j hj => ih j (by omega)
  exact funext fun i => he (rank i+1) i (by omega)

end V88.Ports
