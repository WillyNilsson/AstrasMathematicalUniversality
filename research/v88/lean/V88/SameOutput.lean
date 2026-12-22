import V88.SameAffine

/-! A common array for all polynomial tests within the budget.
No dependence on the individual coefficients enters the choices. -/
namespace V88.Repeat
open Finset Ascent ReadRank
noncomputable section

variable {X : Type} {n T H : ℕ}

def base (n T H : ℕ) := n^n*T*H^n+1
def peak (n T H : ℕ) := n*base n T H^(2^n)*H+1
def factor (n T H : ℕ) := T * peak n T H ^ n + 1
def sample (T H : ℕ) (U : Fin n → X → ℤ) :=
  (factor n T H : ℤ) • pack (base n T H) U

theorem packed (U : Fin n → X → ℤ) (height : ∀ i x, |U i x| ≤ H) (x : X) :
    |pack (base n T H) U x| ≤ peak n T H := by
  let b := base n T H
  have one : (1:ℤ) ≤ b := by unfold b base; norm_cast; omega
  have pos : 0 ≤ (b:ℤ) := by positivity
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine (sum_le_sum (g := fun _ => (b:ℤ)^(2^n)*H) ?_).trans ?_
  · intro i _
    rw [abs_mul,abs_pow,abs_of_nonneg (by positivity)]
    exact mul_le_mul (pow_le_pow_right₀ one
      (Nat.pow_le_pow_right (by decide : 0 < 2) i.isLt.le)) (height i x)
        (abs_nonneg _) (by positivity)
  · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold peak
    push_cast
    unfold b
    linarith

theorem height (U : Fin n → X → ℤ) (fit : ∀ i x, |U i x| ≤ H) (x : X) :
    |sample T H U x| ≤ ((factor n T H*peak n T H:ℕ):ℤ) := by
  simp only [sample,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg
    (show (0:ℤ) ≤ factor n T H by positivity),Nat.cast_mul]
  exact mul_le_mul_of_nonneg_left (packed U fit x) (by positivity)

variable [Fintype X]

theorem all (D : X → ℤ) (U : Fin n → X → ℤ) (M : Fin n → ℕ)
    (tiny : ∀ x, |D x| ≤ 1) {x : X} (one : D x = 1)
    (fit : ∀ i x, |U i x| ≤ M i) (top : ∀ i, M i ≤ H)
    (step : ∀ i, transfers (U i) D (n^n*T*prior M i)) :
    ∀ p : Coeff X n, (∀ i, mass (p i) ≤ T) →
      evaluate p (sample T H U) = 0 → evaluate p D = 0 := by
  have hi (i : Fin n) (y : X) : |U i y| ≤ H :=
    (fit i y).trans (by exact_mod_cast top i)
  have ep : 0 < (base n T H:ℤ) := by unfold base; positivity
  have e := repeat_one ep D U M tiny fit step top (by unfold base; omega)
  exact affine _ _ one e (by unfold peak; omega : 1 ≤ peak n T H)
    (packed U hi) (by unfold factor; positivity : 0 < (factor n T H:ℤ))
    (by unfold factor; omega)

end
end V88.Repeat
