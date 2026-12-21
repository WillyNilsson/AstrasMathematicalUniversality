import V87.Observed

/-!
Test the gain at just the two endpoints. The same proof applies to the
smallest distance seen by the charges and to any compatible local geometry.
-/

open CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace V87
noncomputable section

variable {X : Type*} [CatZeroCone X]

def centre (x y : X) := (2 : ℝ≥0)⁻¹ • (x ∔ y)

/-- The improvement in the local pairing on separating x and y. -/
def gain (B : BusemannPairing X 1) (x y z : X) :=
  B.pair x z + B.pair y z - B.pair (x ∔ y) z

/-- This quantity is at least four times the squared displacement
of the generic midpoint from the local midpoint in a CAT(0) target. -/
def spread (r : X → X → ℝ) (x y : X) :=
  2 * r (centre x y) x ^ 2 + 2 * r (centre x y) y ^ 2 - r x y ^ 2

namespace Compatible

variable {B : BusemannPairing X 1} {r : X → X → ℝ} (h : Compatible B r)
include h

theorem spread_nonneg (x y : X) : 0 ≤ spread r x y := by
  have t := h.triangle x (centre x y) y
  rw [h.symm x (centre x y)] at t
  unfold spread
  linarith only [pow_le_pow_left₀ (h.nonneg ..) t 2,
    sq_nonneg (r (centre x y) x - r (centre x y) y)]

/-- Endpoint form. A common upper bound for both gains therefore
controls the squared distance loss with constant four. -/
theorem secant (x y : X) :
    (dist x y - r x y)^2 + spread r x y ≤
      2 * (gain B x y x + gain B x y y) := by
  have a := h.four x y x y
  have u := h.upper (centre x y) x
  have v := h.upper (centre x y) y
  unfold spread centre gain at *
  simp only [B.pair_self, B.smul_left, CatZeroCone.norm_smul, NNReal.coe_inv,
    NNReal.coe_two] at a u v ⊢
  linarith only [a, u, v, dist_sq_eq x y, norm_coneAdd_sq x y]

theorem loss (x y : X) : (dist x y - r x y)^2 ≤
    2 * (gain B x y x + gain B x y y) :=
  (le_add_of_nonneg_right (h.spread_nonneg x y)).trans (h.secant x y)

omit h in
theorem centre_smul (t : ℝ≥0) (x y : X) : centre (t • x) (t • y) = t • centre x y := by
  rw [centre, centre, ← smul_coneAdd, smul_comm]

/-- Divide the local distances by the chosen magnification. -/
theorem scale (x y : X) (t : ℝ≥0) (ht : 0 < (t : ℝ)) :
    (t : ℝ) * ((dist x y - r (t • x) (t • y) / (t : ℝ)) ^ 2 +
      spread r (t • x) (t • y) / (t : ℝ)^2) ≤
      2 * (gain B x y (t • x) + gain B x y (t • y)) := by
  have base := h.secant (t • x) (t • y)
  simp only [dist_smul_smul, gain, ← smul_coneAdd, B.smul_left] at base
  unfold gain
  field_simp
  linarith only [base]

end Compatible
end
end V87
