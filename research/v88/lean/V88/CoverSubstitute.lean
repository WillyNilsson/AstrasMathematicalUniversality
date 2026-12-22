import V88.CoverRank
import Mathlib.Tactic.Linarith

/-! Postcomposition of a three-point cover, and separation of the
other five fibers in the reconstruction argument. -/
namespace V88.Contact
open SixPoint
noncomputable section

variable {K : Type} [Field K] [CharZero K]

def tailA (u v : K) := (u^2-v^2)^2
def tailB (u v : K) := 4*u^2*v^2

omit [CharZero K] in
theorem denom (u v : K) : tailA u v + tailB u v = (u^2+v^2)^2 := by
  unfold tailA tailB
  ring

omit [CharZero K] in
theorem wronskian (u : K) :
    (4*u*(u^2-1))*tailB u 1 - tailA u 1*(8*u) =
      8*u*(u^2-1)*(u^2+1) := by
  unfold tailA tailB
  ring

theorem standard_image {u v : K} (prim : u ≠ 0 ∨ v ≠ 0)
    (h : u = 0 ∨ v = 0 ∨ u = v) :
    (tailA u v = 0 ∨ tailB u v = 0) ∧
    (regroup (tailA u v) (tailB u v) .third).det ≠ 0 := by
  rw [determinant]
  unfold tailA tailB
  rcases h with hu|hv|e
  · subst u
    have := prim.resolve_left (by simp)
    simp [this]
  · subst v
    have := prim.resolve_right (by simp)
    simp [this]
  subst u
  have hn : v ≠ 0 := prim.elim id id
  simp [hn]

def restHit (u v : K) : Prop :=
  v = 2*u ∨ v = -u ∨ u = 2*v ∨ v = -4*u ∨ v = 5*u

omit [CharZero K] in
theorem outside (u v : K) :
    let a := 3*u
    let b := v - 2*u
    b = 0 ∨ a+b = 0 ∨ a+2*b = 0 ∨ 2*a+b = 0 ∨ b-a = 0 ↔
      restHit u v := by
  dsimp [restHit]
  have h₁ : v-2*u = 0 ↔ v = 2*u := sub_eq_zero
  have h₂ : 3*u+(v-2*u) = 0 ↔ v = -u := by constructor <;> intro e <;> linear_combination e
  have h₃ : 3*u+2*(v-2*u) = 0 ↔ u = 2*v := by
    constructor <;> intro e <;> linear_combination -e
  have h₄ : 2*(3*u)+(v-2*u) = 0 ↔ v = -4*u := by
    constructor <;> intro e <;> linear_combination e
  have h₅ : v-2*u-3*u = 0 ↔ v = 5*u := by
    constructor <;> intro e <;> linear_combination e
  rw [h₁,h₂,h₃,h₄,h₅]

omit [CharZero K] in
theorem from_ratio (u v : K) (n : ℕ) (h : restHit ((n:K)*u) v) :
    ∃ a : ℤ, (a = 4 ∨ a = -2 ∨ a = 1 ∨ a = -8 ∨ a = 10) ∧
      2*v = (a:K)*n*u := by
  rcases h with h|h|h|h|h
  · refine ⟨4,by decide,?_⟩
    push_cast
    linear_combination 2*h
  · refine ⟨-2,by decide,?_⟩
    push_cast
    linear_combination 2*h
  · refine ⟨1,by decide,?_⟩
    push_cast
    linear_combination -h
  · refine ⟨-8,by decide,?_⟩
    push_cast
    linear_combination 2*h
  refine ⟨10,by decide,?_⟩
  push_cast
  linear_combination 2*h

theorem disjoint {u v : K} (hn : u ≠ 0) {n m t : ℕ}
    (l : t < n) (le : n ≤ 2*t) (r : t < m) (re : m ≤ 2*t)
    (h : restHit ((n:K)*u) v) (k : restHit ((m:K)*u) v) : n = m := by
  obtain ⟨a,p,q⟩ := from_ratio u v n h
  obtain ⟨b,s,w⟩ := from_ratio u v m k
  have eq : a*(n:ℤ) = b*(m:ℤ) := by
    have hy := mul_right_cancel₀ hn (q.symm.trans w)
    exact_mod_cast hy
  rcases p with rfl|rfl|rfl|rfl|rfl <;>
    rcases s with rfl|rfl|rfl|rfl|rfl <;> omega

end
end V88.Contact
