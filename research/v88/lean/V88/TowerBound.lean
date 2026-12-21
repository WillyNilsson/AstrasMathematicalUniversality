import V88.Normalize
import V88.Angles

/-! From the integral congruence input to the oblique inequality.
The remaining geometric assumption is explicitly named 'tests'. -/

open Real
open scoped RealInnerProductSpace
noncomputable section

namespace V88.Dual

open Fusion

variable {H V : Type} [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq V]
  [Nontrivial V]

theorem grows (T D : ℕ → Array4 H V ℚ) (hi : ∀ n, T n * D n = 1)
    (ht : ∀ n, T (n+1) = vertical (D n)) (n : ℕ) :
    0 < size T D hi ht n ∧ size T D hi ht n < size T D hi ht (n+1) := by
  have hd : 2 ≤ Fintype.card V := Fintype.one_lt_card
  induction n with
  | zero =>
    rw [initial, after_one]
    omega
  | succ n ih =>
    change 0 < size T D hi ht (n+1) ∧ size T D hi ht (n+1) < size T D hi ht (n+2)
    have he := recurrence T D hi ht n
    have := Nat.mul_le_mul_right (size T D hi ht (n+1)) hd
    omega

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Type} [CommRing S] [Nontrivial S]

def tests (A : Array4 H V ℤ) (P : ℝ) (a a' b b' : E) : Prop :=
  ∀ (T D : ℕ → Array4 H V ℚ), T 0 = (Int.castRingHom ℚ).mapMatrix A →
    ∀ (hi : ∀ n, T n * D n = 1) (ht : ∀ n, T (n+1) = vertical (D n)),
    rayTests P (log (Fintype.card H)) (Fintype.card V)
      (fun i => (size T D hi ht i : ℝ)) a a' b b'

theorem tower_bound (f : ℤ →+* S) {A : Array4 H V ℤ} (h : f.mapMatrix A = 1)
    {P : ℝ} (e : E) (he : ‖e‖ = 1) (a a' b b' : E) (t : tests A P a a' b b') :
    let d : ℝ := Fintype.card V
    let X := log (Fintype.card H) • (a - a')
    share d * ‖X‖ + ‖(1-share d) • X + log d • (b'-b)‖ ≤ P := by
  obtain ⟨T, D, hA, hi, ht⟩ := integral_iteration f h
  have hd : 2 ≤ Fintype.card V := Fintype.one_lt_card
  refine oblique (by exact_mod_cast hd) _ ?_ ?_ ?_ ?_ e he a a' b b' (t T D hA hi ht)
  · intro n
    exact_mod_cast (grows T D hi ht n).1
  · simp [initial]
  · simp [after_one]
  · intro n
    exact_mod_cast recurrence T D hi ht n

theorem square_lower (f : ℤ →+* S) {A : Array4 H V ℤ} (h : f.mapMatrix A = 1)
    (hq : Fintype.card H = 2) (hd : Fintype.card V = 2)
    {P : ℝ} (a a' b b' : E) (hx : ‖a-a'‖ = 2) (hy : ‖b'-b‖ = 2)
    (hp : ⟪a-a',b'-b⟫ = 0) (t : tests A P a a' b b') : (1+√5)*log 2 ≤ P := by
  have hu : ‖((1:ℝ)/2) • (a-a')‖ = 1 := by
    rw [norm_smul_of_nonneg (by norm_num), hx]
    norm_num
  have hL : 0 ≤ log 2 := log_nonneg (by norm_num)
  have he := tower_bound f h _ hu a a' b b' t
  dsimp only at he
  rw [hq, hd, Nat.cast_ofNat] at he
  rw [binary_square _ (log 2) hL] at he
  · exact he
  · rw [norm_smul_of_nonneg hL, hx, mul_comm]
  · rw [norm_smul_of_nonneg hL, hy, mul_comm]
  · rw [real_inner_smul_left, real_inner_smul_right, hp, mul_zero, mul_zero]

end V88.Dual
