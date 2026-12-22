import V88.SameSymm
import V88.ReadInterval

/-! Integer budgets for the two operations in the combined test. -/
namespace V88.Repeat
open Finset Ascent ReadRank
noncomputable section

variable {X : Type} [Fintype X] {n T M : ℕ}

theorem symm_bound (h : (Fin n → X) → ℤ) (small : mass h ≤ T) :
    mass (symm h) ≤ ((n^n*T:ℕ):ℤ) := by
  have one (a : Choice n) (ha : a ∈ choices n) :
      ∑ v : Fin n → X, |h (v ∘ a)| = mass h := by
    have e := rearrange (fun v => |h v|) (fun _ _ => 1) a ha
    simpa [tensor,dotProduct,mass,Function.comp_def] using e
  apply (sum_le_sum (s := univ) (fun v _ => abs_sum_le_sum_abs
    (fun a => h (v ∘ a)) (choices n))).trans
  rw [sum_comm]
  have z : (#(choices n):ℤ) ≤ n^n := by
    have v := card_le_univ (choices n)
    rw [show Fintype.card (Choice n) = n^n by simp [Choice]] at v
    exact_mod_cast v
  refine (sum_le_sum (g := fun _ => (T:ℤ)) (fun a ha => (one a ha).trans_le small)).trans ?_
  rw [sum_const,nsmul_eq_mul,Nat.cast_mul,Nat.cast_pow]
  exact mul_le_mul_of_nonneg_right z (by positivity)

theorem no_carry (h : (Fin n → X) → ℤ) (small : mass h ≤ T)
    (U : Fin n → X → ℤ) (height : ∀ i x, |U i x| ≤ M) :
    ∑ a : Choice n, |h ⬝ᵥ tensor (U ∘ a)| ≤ ((n^n*T*M^n:ℕ):ℤ) := by
  have bound (a : Choice n) (v : Fin n → X) :
      |tensor (U ∘ a) v| ≤ ((M^n:ℕ):ℤ) := by
    rw [tensor,Finset.abs_prod]
    refine (prod_le_prod₀ (s := univ) (fun _ _ => abs_nonneg _)
      (g := fun _ => (M:ℤ)) (fun i _ => height (a i) (v i))).trans_eq ?_
    simp
  refine (sum_le_sum (g := fun _ => ((T:ℤ)*((M^n:ℕ):ℤ))) (fun a _ =>
    (value _ (bound a) h).trans (mul_le_mul_of_nonneg_right small (by positivity)))).trans_eq ?_
  simp [Choice,mul_assoc]

theorem same {b : ℤ} (pos : 0 < b) (U : Fin n → X → ℤ) (D : X → ℤ)
    (height : ∀ i x, |U i x| ≤ M) (wide : ((n^n*T*M^n:ℕ):ℤ) < b)
    (ordered : transfers (tensor U) (pure n D) (n^n*T)) :
    transfers (pure n (pack b U)) (pure n D) T := by
  intro h small
  exact criterion pos U D h ((no_carry h small U height).trans_lt wide)
    (ordered (symm h) (symm_bound h small))

end
end V88.Repeat
