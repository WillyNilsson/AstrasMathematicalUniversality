import V88.PortSigns

/-! Exact energy identity for the port signs, applied to each fixed
exterior coordinate. Real and imaginary parts may be treated separately. -/

namespace V88.Ports

open Finset
open scoped Classical

variable {I A U : Type} [Fintype I] [Fintype A] [Fintype U]
  (read : U → I → A) (hin : Function.Injective read) (c : U → ℝ)

include hin in
omit [Fintype U] in
theorem entry (u v : U) :
    (∑ s : I → A → Bool, (phase s (read u)*c u)*(phase s (read v)*c v)) =
    if u = v then Fintype.card (I → A → Bool) * c u ^ 2 else 0 := by
  have eq (s : I → A → Bool) :
      (phase s (read u)*c u)*(phase s (read v)*c v) =
      (phase s (read u)*phase s (read v))*(c u*c v) := by ring
  simp_rw [eq]
  rw [← sum_mul]
  by_cases he : u = v
  · subst v
    rw [diagonal, ite_eq_left rfl, sq]
  · rw [orthogonal (hin.ne he), zero_mul, ite_eq_right he]

include hin in
theorem mass :
    (∑ s : I → A → Bool, (∑ u, phase s (read u) * c u)^2) =
    Fintype.card (I → A → Bool) * ∑ u, c u ^ 2 := by
  have sqexp (s : I → A → Bool) :
      (∑ u, phase s (read u) * c u)^2 =
       ∑ u, ∑ v, (phase s (read u)*c u)*(phase s (read v)*c v) := by
    simp only [sq, sum_mul, mul_sum]
    rw [sum_comm]
  simp_rw [sqexp]
  rw [sum_comm, mul_sum]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  simp_rw [entry read hin c]
  simp

end V88.Ports
