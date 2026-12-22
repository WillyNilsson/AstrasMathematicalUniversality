import New.Foundations.Filtration.BusemannPairing

/-!
The smallest local pseudometric determined by the charges alone.
It is the Lipschitz seminorm of the difference of two charges as
functions of the generic direction. No local building is required.
-/

open CatZeroCone
open scoped NNReal RealInnerProductSpace

namespace V87
noncomputable section

variable {X : Type*} [CatZeroCone X]

/-- A compatible distance may identify different generic points. -/
structure Compatible (B : BusemannPairing X 1) (r : X → X → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ r x y
  symm : ∀ x y, r x y = r y x
  triangle : ∀ x y z, r x z ≤ r x y + r y z
  upper : ∀ x y, (r x y)^2 ≤ ‖x‖^2 + ‖y‖^2 - 2 * B.pair x y
  four : ∀ a b x y, B.pair a x - B.pair b x - (B.pair a y - B.pair b y) ≤
    dist a b * r x y

variable (B : BusemannPairing X 1)

private def slopes (x y : X) : Set ℝ :=
  {z | ∃ a b : X, dist a b ≤ 1 ∧ z = B.pair a x - B.pair b x - (B.pair a y - B.pair b y)}

def observed (x y : X) : ℝ := sSup (slopes B x y)

private theorem zero_mem (x y : X) : 0 ∈ slopes B x y := ⟨0, 0, by simp, by simp⟩

private theorem cap (x y : X) :
    ∀ z ∈ slopes B x y, z ≤ Real.sqrt (1 * (2 * B.defect x y)) := by
  rintro z ⟨a, b, d, rfl⟩
  exact (B.sub_sub_le_sqrt a b x y).trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) d)

private theorem bounded (x y : X) : BddAbove (slopes B x y) :=
  ⟨_, fun _ h => cap B x y _ h⟩

theorem observed_nonneg (x y : X) : 0 ≤ observed B x y :=
  le_csSup (bounded ..) (zero_mem ..)

theorem observed_le {x y : X} {r : ℝ} (h : ∀ a b : X, dist a b ≤ 1 →
    B.pair a x - B.pair b x - (B.pair a y - B.pair b y) ≤ r) :
    observed B x y ≤ r := by
  apply csSup_le ⟨0, zero_mem B x y⟩
  rintro z ⟨a, b, d, rfl⟩
  exact h a b d

theorem le_observed {a b : X} (x y : X) (h : dist a b ≤ 1) :
    B.pair a x - B.pair b x - (B.pair a y - B.pair b y) ≤ observed B x y :=
  le_csSup (bounded ..) ⟨a, b, h, rfl⟩

theorem compatible_observed : Compatible B (observed B) where
  nonneg := observed_nonneg B
  symm x y := by
    have le (p q : X) : observed B p q ≤ observed B q p := by
      refine observed_le B fun a b d => ?_
      linarith only [le_observed B q p (a := b) (b := a) (by rwa [dist_comm])]
    exact le_antisymm (le x y) (le y x)
  triangle x y z := by
    refine observed_le B fun a b d => ?_
    linarith only [le_observed B x y d, le_observed B y z d]
  upper x y := by
    have h : observed B x y ≤ Real.sqrt (1 * (2 * B.defect x y)) :=
      csSup_le ⟨_, zero_mem ..⟩ (cap B x y)
    have h' := pow_le_pow_left₀ (observed_nonneg ..) h 2
    rw [Real.sq_sqrt (by linarith [B.defect_nonneg x y]), BusemannPairing.defect] at h'
    linarith only [h']
  four a b x y := by
    by_cases h : a = b
    · simp [h]
    have d := dist_pos.mpr h
    let t := ((dist a b)⁻¹).toNNReal
    have tc : (t : ℝ) = (dist a b)⁻¹ := Real.coe_toNNReal _ (by positivity)
    have u : dist (t • a) (t • b) ≤ 1 := by
      rw [dist_smul_smul, tc, inv_mul_cancel₀ d.ne']
    have hh := le_observed B x y u
    rw [B.smul_left, B.smul_left, B.smul_left, B.smul_left, tc,
      ← mul_sub, ← mul_sub, ← mul_sub, inv_mul_le_iff₀ d] at hh
    exact hh

namespace Compatible

variable {B} {r : X → X → ℝ} (h : Compatible B r)
include h

theorem le (x y : X) : r x y ≤ dist x y := by
  apply le_of_sq_le_sq _ dist_nonneg
  rw [dist_sq_eq]
  linarith only [h.upper x y, B.inner_le x y]

theorem least (x y : X) : observed B x y ≤ r x y := by
  refine observed_le B fun a b d => ?_
  exact (h.four a b x y).trans (mul_le_of_le_one_left (h.nonneg ..) d)

/-- Either order of the pairing detects *all* compatible distances. -/
theorem squeeze (x y : X) :
    (dist x y - r x y)^2 ≤ 2 * (B.pair x y - ⟪x, y⟫) ∧
    2 * (B.pair x y - ⟪x, y⟫) ≤ dist x y ^ 2 - r x y ^ 2 := by
  have a := h.four x y x y
  rw [B.pair_self, B.pair_self] at a
  have b := h.upper y x
  rw [h.symm y x] at b
  constructor <;> linarith only [a, b, h.upper x y, dist_sq_eq x y]

theorem exact (x y : X) :
    r x y = dist x y ↔ B.pair x y = ⟪x, y⟫ := by
  obtain ⟨l, u⟩ := h.squeeze x y
  constructor
  · intro eq
    rw [eq] at u
    linarith only [u, B.inner_le x y]
  · intro eq
    rw [eq] at l
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith only [l]) (sq_nonneg _)))).symm

end Compatible
end
end V87
