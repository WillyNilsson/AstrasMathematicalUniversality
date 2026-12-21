import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-! Charges in units of one uniformizer. Below the threshold the largest
charge decides. Above it the excess charges add, with multiplicity. -/

namespace V88.Charges

def join (c a b : ℕ) := max (max a b) (a + b - c)

theorem low {c a b t : ℕ} (ht : t ≤ c) :
    join c a b ≤ t ↔ a ≤ t ∧ b ≤ t := by
  unfold join
  omega

theorem high (c a b : ℕ) : join c a b - c = (a - c) + (b - c) := by
  unfold join
  omega

theorem monotone {c a b x y : ℕ} (h : a ≤ x) (k : b ≤ y) :
    join c a b ≤ join c x y := by
  unfold join
  omega

variable {ι : Type} (c : ℕ) (w : ι → ℕ)

def total : List ι → ℕ
  | [] => 0
  | i :: l => join c (w i) (total l)

theorem combine (l k : List ι) :
    total c w (l ++ k) = join c (total c w l) (total c w k) := by
  induction l with
  | nil =>
    simp only [List.nil_append, total]
    unfold join
    omega
  | cons i l ih =>
    rw [List.cons_append, total, ih, total]
    unfold join
    omega

theorem affordable (l : List ι) {t : ℕ} (ht : t ≤ c) :
    total c w l ≤ t ↔ ∀ i ∈ l, w i ≤ t := by
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    rw [total, low ht, ih]
    simp

theorem excess (l : List ι) :
    total c w l - c = (l.map (fun i => w i - c)).sum := by
  induction l with
  | nil => simp [total]
  | cons i l ih => simp only [total, high, ih, List.map_cons, List.sum_cons]

theorem saturated (l : List ι) {s : ℕ} :
    total c w l ≤ c + s ↔ (l.map (fun i => w i - c)).sum ≤ s := by
  rw [← excess]
  omega

end V88.Charges
