import V88.SameLower

/-! A final scalar separates the homogeneous parts. Coefficients
are integral linear combinations of ordered monomials. -/
namespace V88.Repeat
open Finset Ascent ReadRank
noncomputable section

variable {X : Type} [Fintype X] {n T H : ℕ}

abbrev Coeff (X : Type) (n : ℕ) := (i : Fin (n+1)) → (Fin i.val → X) → ℤ

def evaluate (p : Coeff X n) (U : X → ℤ) := ∑ i, p i ⬝ᵥ pure i.val U

theorem scalar (h : (Fin n → X) → ℤ) (U : X → ℤ) (c : ℤ) :
    h ⬝ᵥ pure n (c • U) = c^n*(h ⬝ᵥ pure n U) := by
  simp only [dotProduct,pure,tensor,Pi.smul_apply,smul_eq_mul,prod_mul_distrib,
    prod_const,card_univ,Fintype.card_fin,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

theorem each (h : (Fin n → X) → ℤ) (small : mass h ≤ T) (U : X → ℤ)
    (height : ∀ x, |U x| ≤ H) :
    |h ⬝ᵥ pure n U| ≤ ((T*H^n:ℕ):ℤ) := by
  have bound (v : Fin n → X) : |pure n U v| ≤ ((H^n:ℕ):ℤ) := by
    rw [pure,tensor,Finset.abs_prod]
    refine (prod_le_prod₀ (s := univ) (fun _ _ => abs_nonneg _)
      (g := fun _ => (H:ℤ)) (fun i _ => height (v i))).trans_eq ?_
    simp
  rw [Nat.cast_mul]
  exact (value _ bound h).trans (mul_le_mul_of_nonneg_right small (by positivity))

theorem affine (S D : X → ℤ) {x : X} (one : D x = 1)
    (test : transfers (pure n S) (pure n D) T)
    (ph : 1 ≤ H) (height : ∀ x, |S x| ≤ H)
    {c : ℤ} (pos : 0 < c) (wide : ((T*H^n:ℕ):ℤ) < c)
    (p : Coeff X n) (small : ∀ i, mass (p i) ≤ T)
    (kill : evaluate p (c • S) = 0) : evaluate p D = 0 := by
  let a (i : Fin (n+1)) := p i ⬝ᵥ pure i.val S
  have fits (i : Fin (n+1)) : |a i| < c := by
    apply lt_of_le_of_lt (each _ (small i) _ height)
    apply lt_of_le_of_lt _ wide
    exact_mod_cast Nat.mul_le_mul_left T (Nat.pow_le_pow_right ph (Nat.le_of_lt_succ i.isLt))
  have eq : ∑ i, c^i.val*a i = 0 := by
    unfold evaluate at kill
    simp_rw [scalar] at kill
    exact kill
  have all := digits_zero pos _ a fits eq
  exact sum_eq_zero fun i _ =>
    lower S D one test _ (Nat.le_of_lt_succ i.isLt) _ (small i) (all i)

end
end V88.Repeat
