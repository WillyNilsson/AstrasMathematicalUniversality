import V88.Retention

/-!
Two integer arrays from a bounded-height approximation. One controls the
low error directly, the other uses the high divisibility to raise the modulus.
The same small-value power hypothesis is used twice on the same placement.
-/

open Filter Real
open scoped Classical

noncomputable section

namespace V88.Retain

variable {I : Type} (P : Costs I)

structure Hypotheses (L : (I → ℤ) → ℝ) : Prop where
  zero : P.r 0 = 0
  pos : ∀ X, X ≠ 0 → 0 < P.r X
  pure : ∀ (k : ℤ), k ≠ 0 → ∀ A, P.r (k • A) = P.r A
  add : ∀ X Y, P.r (X+Y) ≤ P.r X + P.r Y
  nn : ∀ X, X ≠ 0 → 0 ≤ L X
  test : ∀ X, X ≠ 0 → PowerTest P 2 X (L X)

variable {L : (I → ℤ) → ℝ}

def small (L : (I → ℤ) → ℝ) (X : I → ℤ) (j : ℕ) (d : ℝ) :=
  X ≠ 0 → L X ≤ (1-d)*((j:ℝ)*log 2)

theorem one (H : Hypotheses P L) (X A : I → ℤ) (d : ℝ) (j : ℕ) (hj : 0 < j)
    (cl : small L X j d) (cong : ∀ i, (2:ℤ)^j ∣ X i - A i) :
    ((2:ℝ)^d-1)*P.r X ≤ 2*P.r A := by
  by_cases hx : X = 0
  · rw [hx, H.zero, mul_zero]
    exact mul_nonneg (by norm_num) (P.nn _)
  have he := quantitative P 2 j X A (L X) 2 (by decide)
    hj (by norm_num) (H.pos X hx) (H.nn X hx) (H.test X hx) (by simpa using cong)
  norm_num only [Nat.cast_ofNat] at he
  have hp : 0 < (j:ℝ)*log 2 := mul_pos (by exact_mod_cast hj) (log_pos (by norm_num))
  have hd : d ≤ 1 - L X / ((j:ℝ)*log 2) := by
    have := (div_le_iff₀ hp).mpr (cl hx)
    linarith
  have hle := (Real.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num) hd).trans he
  have h := mul_le_mul_of_nonneg_right hle (P.nn X)
  have hr : (1+2*(P.r A / P.r X))*P.r X = P.r X + 2*P.r A := by
    have := H.pos X hx
    field_simp
  rw [hr] at h
  linarith

def low (h c : ℕ) (S Z A : I → ℤ) : I → ℤ := (2:ℤ)^h • (S - (2:ℤ)^c • Z) - A

def high (h c : ℕ) (Z A : I → ℤ) : I → ℤ := (2:ℤ)^(h+c) • Z + A

theorem two (H : Hypotheses P L) (S Z A : I → ℤ) (d : ℝ)
    (hd : 0 < d) (h c : ℕ) (hh : 0 < h)
    (first : small L (low h c S Z A) h d) (second : small L (high h c Z A) (h+c) d) :
    ((2:ℝ)^d-1)*P.r S ≤ 4*P.r A := by
  have hl := one P H _ (-A) d _ hh first (fun i => by
    simp [low])
  have hu := one P H _ A d _ (Nat.add_pos_left hh _) second (fun i => by
    simp [high])
  have hneg : P.r (-A) = P.r A := by simpa using H.pure (-1) (by decide) A
  rw [hneg] at hl
  have eq : low h c S Z A + high h c Z A = (2:ℤ)^h • S := by
    ext i
    simp only [low, high, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, pow_add]
    ring
  have hs := H.add (low h c S Z A) (high h c Z A)
  rw [eq, H.pure _ (by positivity)] at hs
  have hd' := sub_nonneg.mpr (Real.one_le_rpow (x := 2) (by norm_num) hd.le)
  refine (mul_le_mul_of_nonneg_left hs hd').trans ?_
  rw [mul_add]
  linarith

end V88.Retain
