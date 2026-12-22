import V88.SameDigit
import V88.AscentRow

/-! Expand a homogeneous polynomial on one combined array and
isolate the part multilinear in the original arrays. -/
namespace V88.Repeat
open Finset Ascent
noncomputable section

variable {X : Type} {n : ℕ}

def pack (b : ℤ) (U : Fin n → X → ℤ) (x : X) :=
  ∑ i, b^(2^i.val)*U i x

def pure (n : ℕ) (u : X → ℤ) := tensor (fun _ : Fin n => u)

theorem entries (b : ℤ) (U : Fin n → X → ℤ) (v : Fin n → X) :
    pure n (pack b U) v = ∑ a : Choice n, b^(power a)*tensor (U ∘ a) v := by
  unfold pure tensor pack
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  rfl

variable [Fintype X]

theorem expand (b : ℤ) (U : Fin n → X → ℤ) (h : (Fin n → X) → ℤ) :
    h ⬝ᵥ pure n (pack b U) =
      ∑ a : Choice n, b^(power a)*(h ⬝ᵥ tensor (U ∘ a)) := by
  simp only [dotProduct,entries,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

theorem distinct {b : ℤ} (pos : 0 < b) (U : Fin n → X → ℤ)
    (h : (Fin n → X) → ℤ)
    (small : ∑ a : Choice n, |h ⬝ᵥ tensor (U ∘ a)| < b)
    (kill : h ⬝ᵥ pure n (pack b U) = 0) :
    ∑ a ∈ choices n, h ⬝ᵥ tensor (U ∘ a) = 0 := by
  rw [expand] at kill
  exact fiber power pos _ small kill (2^n-1)

end
end V88.Repeat
