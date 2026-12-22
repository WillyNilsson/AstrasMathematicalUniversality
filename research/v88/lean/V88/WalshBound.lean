import V88.WalshMass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Termwise mass control. Arbitrary permutations on both sides are
allowed for the lower bound. Either weight can be zero. -/
namespace V88.Relabel
open Finset
noncomputable section

structure Weighted (r : ℕ) where
  p : Equiv.Perm (Words r)
  q : Equiv.Perm (Words r)
  a : Words r → ℝ
  b : Words r → ℝ
  left : ℝ
  right : ℝ
  ha : ∀ x, |a x| ≤ left
  hb : ∀ y, |b y| ≤ right

variable {r : ℕ} (T : Weighted r)

def Weighted.entry (x y : Words r) := T.a x * realW (T.p x) (T.q y) * T.b y
def Weighted.cost := T.left*T.right

theorem coordinates (x y : Words r) : |T.entry x y| ≤ T.cost := by
  have he : |realW (T.p x) (T.q y)| = 1 := by
    rcases signW (T.p x) (T.q y) with h|h <;> simp [realW,h]
  rw [Weighted.entry,Weighted.cost,abs_mul,abs_mul,he,mul_one]
  exact mul_le_mul (T.ha x) (T.hb y) (abs_nonneg _) ((abs_nonneg _).trans (T.ha x))

theorem square_sum (a : Words r → ℝ) (l : ℝ) (h : ∀ x, |a x| ≤ l) :
    (∑ x, a x ^ 2) ≤ (Fintype.card (Words r) : ℝ) * l^2 := by
  calc
    _ ≤ ∑ _x : Words r, l^2 := Finset.sum_le_sum fun x _ => by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h x) 2
    _ = _ := by simp

theorem contribution : (∑ x, ∑ y, T.entry x y) ≤ ((2:ℝ)^r)^3 * T.cost := by
  have hn : 0 ≤ T.cost := (abs_nonneg _).trans (coordinates T 0 0)
  apply le_of_sq_le_sq _ (by positivity)
  have he := mass_sq T.p T.q T.a T.b
  refine he.trans ?_
  refine (mul_le_mul (square_sum T.a _ T.ha)
    (mul_le_mul_of_nonneg_left (square_sum T.b _ T.hb) (by positivity))
    (by positivity) (by positivity)).trans ?_
  rw [size_words,Weighted.cost]
  push_cast
  exact le_of_eq (by ring)

variable {S : Type} [Fintype S] (f : S → Weighted r)

def output (x y : Words r) := ∑ s, (f s).entry x y
def total := ∑ s, (f s).cost

theorem control (x y : Words r) : |output f x y| ≤ total f :=
  (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => coordinates (f s) x y)

theorem required {u : ℝ} (h : ∀ x y, u ≤ output f x y) : (2:ℝ)^r * u ≤ total f := by
  have he : (Fintype.card (Words r) : ℝ)^2 * u ≤ ((2:ℝ)^r)^3 * total f := by
    calc
      _ = ∑ _x : Words r, ∑ _y : Words r, u := by simp [sq,mul_assoc]
      _ ≤ ∑ x, ∑ y, output f x y :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => h x y
      _ = ∑ s, ∑ x, ∑ y, (f s).entry x y := by
        unfold output
        simp_rw [Finset.sum_comm (s := (univ : Finset (Words r)))
          (t := (univ : Finset S))]
      _ ≤ _ := by
        rw [total,Finset.mul_sum]
        exact Finset.sum_le_sum fun s _ => contribution (f s)
  rw [size_words] at he
  push_cast at he
  apply (mul_le_mul_iff_right₀ (show 0 < ((2:ℝ)^r)^3 by positivity)).mp
  convert he using 1
  ring

end
end V88.Relabel
