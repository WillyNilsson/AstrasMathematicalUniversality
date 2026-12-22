import V88.OneArray

/-! No chosen global integral lift is needed. The input pair in
each residue field need only be nonzero. -/
namespace V88.SixPoint
open Grouping
noncomputable section

variable {K : Type} [Field K]

theorem primitive_pair {a b : K} (h : a ≠ 0 ∨ b ≠ 0) : IsCoprime a b := by
  rcases h with ha|hb
  · exact ⟨a⁻¹,0,by simp [ha]⟩
  exact ⟨0,b⁻¹,by simp [hb]⟩

theorem over_field [DecidableEq K] {a b : K} (h : a ≠ 0 ∨ b ≠ 0) :
    (regroup a b first).rank = (if a = 0 then 1 else if a+2*b=0 then 3 else 4) ∧
    (regroup a b second).rank = (if b = 0 then 1 else if 2*a+b=0 then 3 else 4) ∧
    (regroup a b third).rank = (if a+b = 0 then 1 else if b-a=0 then 3 else 4) := by
  have co := primitive_pair h
  obtain ⟨e,f,g⟩ := frames a b
  have h₁ : IsCoprime b (-(a+b)) := by
    simpa using (co.symm.add_mul_right_right 1).neg_right
  have h₂ : IsCoprime a (-(a+b)) := by
    simpa [add_comm b a] using (co.add_mul_right_right 1).neg_right
  rw [e,f,g,frame_rank h₁ (by ring),frame_rank h₂ (by ring),
    frame_rank co.neg_neg (by ring),smith_rank,smith_rank,smith_rank,
    show b-(-(a+b)) = a+2*b by ring, show a-(-(a+b)) = 2*a+b by ring,
    show -a- -b = b-a by ring]
  exact ⟨rfl,rfl,rfl⟩

theorem determinant {R : Type} [CommRing R] (a b : R) :
    (regroup a b third).det = (a+b)^3*(b-a) := by
  rw [(frames a b).2.2,frame_det (by ring),smith_det]
  ring

end
end V88.SixPoint
