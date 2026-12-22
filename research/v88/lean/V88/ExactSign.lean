import V88.ExactBasis

/-! No bound on the magnitude or height of any multiplier. -/
namespace V88.ExactSupport
open Finset
noncomputable section

variable {X S : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype S]

def limit (m : ℕ) := (m * (2 * 2^m)^m * m.factorial)^2

theorem signs (H : S → X → X → ℝ)
    (hs : ∀ s i j, H s i j = 1 ∨ H s i j = -1)
    (ho : ∀ s i j, ∑ y, H s i y * H s j y = if i = j then (Fintype.card X : ℝ) else 0)
    (a b : X → S → ℝ) (he : ∀ x y, ∑ s, H s x y * (a x s * b y s) = 1) :
    Fintype.card X ≤ limit (Fintype.card S) := by
  classical
  let r (j : S → Bool) (s : S) : ℝ := if j s then 1 else -1
  let p (x y : X) (s : S) := decide (H s x y = 1)
  have hr (x y : X) (s : S) : r (p x y) s = H s x y := by
    rcases hs s x y with h|h <;> norm_num [r,p,h]
  have ho' (s : S) (i j : X) : ∑ y, r (p i y) s*r (p j y) s =
      if i = j then (Fintype.card X : ℝ) else 0 := by
    simp_rw [hr]
    exact ho s i j
  have he' (x y : X) : test (a x) (b y) (r (p x y)) = 1 := by
    simp_rw [test,hr]
    exact he x y
  have hc (y : X) : ∃ c : S → ℝ,
      (∀ s, |c s| ≤ (Fintype.card S).factorial) ∧
      ∀ j, test (a y) (b y) (r j) = 1 → (∑ s, r j s * c s) = 1 := by
    let P := {j : S → Bool // test (a y) (b y) (r j) = 1}
    let A : Matrix P S ℝ := Matrix.of fun j s => r j.val s
    have hi (j : P) (s : S) : ∃ z : ℤ, A j s = z := by
      change ∃ z : ℤ, (if j.val s then (1:ℝ) else -1) = z
      split
      · exact ⟨1,by simp⟩
      · exact ⟨-1,by simp⟩
    have hu (j : P) (s : S) : |A j s| ≤ 1 := by
      change |if j.val s then (1:ℝ) else -1| ≤ 1
      split <;> simp
    obtain ⟨c,hc,h⟩ := bounded A hi hu (fun s => a y s * b y s) (fun j => j.property)
    exact ⟨c,hc,fun j hj => h ⟨j,hj⟩⟩
  have hx := joint r p a b ho' he' (Fintype.card S).factorial (by positivity) hc
  rw [Fintype.card_fun,Fintype.card_bool] at hx
  unfold limit
  exact_mod_cast hx

end
end V88.ExactSupport
