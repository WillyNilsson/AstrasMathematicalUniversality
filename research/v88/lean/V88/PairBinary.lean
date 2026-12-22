import V88.PairSlice

/-! Two horizontal letters, two vertical letters. Polarizing the
determinant of the two off-diagonal slices retains the factor 4. -/
namespace V88.Pairing
open Matrix
noncomputable section

abbrev B := Fin 2
abbrev Mat (K : Type) := Matrix B B K

variable {K : Type} [Field K]

def sym (p q : B → K) : Mat K := vecMulVec p q + vecMulVec q p
def wedge (p q : B → K) := p 0 * q 1 - p 1 * q 0
def polar (U V : Mat K) := (U + V).det - U.det - V.det

theorem form (p q : B → K) (C D : Mat K) :
    slice p q C D = C * sym p q * D.transpose := by
  rw [split,sym,Matrix.mul_add,Matrix.add_mul]
  simp only [mul_vecMulVec,vecMulVec_mul,vecMul_transpose]

theorem det_sym (p q : B → K) :
    (sym p q).det = -(wedge p q)^2 := by
  rw [det_fin_two]
  simp only [sym,wedge,Matrix.add_apply,vecMulVec_apply]
  ring

theorem polar_sym (p q r s : B → K) :
    polar (sym p s) (sym r q) =
      -(4 * wedge p q * wedge r s - 2 * wedge p s * wedge r q) := by
  simp only [polar,det_fin_two,sym,wedge,Matrix.add_apply,vecMulVec_apply]
  ring

theorem det_slice (p q : B → K) (C D : Mat K) :
    (slice p q C D).det = -(C.det * D.det) * (wedge p q)^2 := by
  rw [form,det_mul,det_mul,det_transpose,det_sym]
  ring

theorem polar_slice (p q r s : B → K) (C D : Mat K) :
    polar (slice p s C D) (slice r q C D) =
      -(C.det * D.det) * (4 * wedge p q * wedge r s - 2 * wedge p s * wedge r q) := by
  have hp := polar_sym p q r s
  rw [polar] at hp
  rw [form,form,polar,← Matrix.add_mul,← Matrix.mul_add]
  simp only [det_mul,det_transpose]
  rw [← neg_mul_eq_neg_mul,← mul_neg,← hp]
  ring

theorem square_roots (p q r s : B → K) (C D : Mat K) :
    ∃ a b : K,
      a^2 = (slice p q C D).det * (slice r s C D).det ∧
      b^2 = (slice p s C D).det * (slice r q C D).det ∧
      polar (slice p s C D) (slice r q C D) = 4*a - 2*b := by
  refine ⟨-(C.det*D.det)*wedge p q*wedge r s,-(C.det*D.det)*wedge p s*wedge r q,?_,?_,?_⟩
  · rw [det_slice,det_slice]
    ring
  · rw [det_slice,det_slice]
    ring
  · rw [polar_slice]
    ring

end
end V88.Pairing
