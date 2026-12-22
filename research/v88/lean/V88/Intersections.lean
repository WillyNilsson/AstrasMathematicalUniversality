import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Inclusion-exclusion for shared second labels. The recursion expands
to all subsets of the list and the initial singleton. The argument U
holds the extra items carried by a term. No probabilities are used. -/

noncomputable section
namespace V88.Profiles

variable {ι : Type}

def alt (g : List ι → ℝ) (b : ι) : List ι → List ι → ℝ
  | [], U => g (b::U) - g U
  | a::l, U => alt g b l U - alt g b l (a::U)

def low (x : ι → ℝ) (b : ι) : List ι → ℝ
  | [] => x b
  | a::l => min (x a) (low x b l)

def top (x : ι → ℝ) (t : ℝ) : List ι → ℝ
  | [] => t
  | a::l => max (x a) (top x t l)

theorem split (x y t : ℝ) :
    max (x-t) 0 - max (x-max y t) 0 = max (min y x-t) 0 := by
  rcases le_total y t with h|h
  · rw [max_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr ((min_le_left y x).trans h))]
  rw [max_eq_left h]
  rcases le_total y x with h'|h'
  · rw [min_eq_left h', max_eq_left (sub_nonneg.mpr (h.trans h')),
      max_eq_left (sub_nonneg.mpr h'), max_eq_left (sub_nonneg.mpr h)]
    ring
  rw [min_eq_right h', max_eq_right (sub_nonpos.mpr h'), sub_zero]

theorem inclusion (x : ι → ℝ) (t : ℝ) (b : ι) (l U : List ι) :
    alt (top x t) b l U = max (low x b l - top x t U) 0 := by
  induction l generalizing U with
  | nil =>
    simp only [alt, top, low]
    rw [← max_sub_sub_right]
    simp
  | cons a l ih =>
    rw [alt, ih, ih, top, low, split]

theorem alt_error (f g : List ι → ℝ) {δ : ℝ} (h : ∀ l, 0 ≤ f l - g l ∧ f l - g l ≤ δ)
    (b : ι) (l U : List ι) : |alt f b l U - alt g b l U| ≤ 2^l.length * δ := by
  induction l generalizing U with
  | nil =>
    simp only [alt, List.length_nil, pow_zero, one_mul]
    rw [abs_le]
    constructor <;> linarith [(h U).1, (h U).2, (h (b::U)).1, (h (b::U)).2]
  | cons a l ih =>
    rw [alt, alt, List.length_cons, pow_succ, abs_le]
    have h1 := abs_le.mp (ih U)
    have h2 := abs_le.mp (ih (a::U))
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

theorem outward {b y y' t L : ℝ} (h : b = y - L*(y'-y)) (hl : 0 < L)
    (hu : t ≤ y) : max (min t y' - b) 0 = max (t-b) 0 := by
  rcases le_total t y' with e|e
  · rw [min_eq_left e]
  have hb : t ≤ b := by nlinarith
  rw [min_eq_right e, max_eq_right (sub_nonpos.mpr (e.trans hb)),
      max_eq_right (sub_nonpos.mpr hb)]

end V88.Profiles
