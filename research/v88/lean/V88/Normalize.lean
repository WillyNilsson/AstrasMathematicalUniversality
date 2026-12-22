import V88.Frames

/-! Any faithful lifting to the rationals normalizes the entire integral
adjugate sequence at once. The residue only has to be nontrivial. -/

noncomputable section

open Matrix

namespace V88.Dual

variable {H V R S : Type} [Fintype H] [Fintype V] [DecidableEq H] [DecidableEq V]
  [CommRing R] [CommRing S] [Nontrivial S]

def scale (A : ℕ → Array4 H V ℚ) : ℕ → ℚ
  | 0 => 1
  | n+1 => (scale A n * (A n).det)⁻¹

theorem scale_ne {A : ℕ → Array4 H V ℚ} (hd : ∀ n, (A n).det ≠ 0) (n : ℕ) :
    scale A n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact inv_ne_zero (mul_ne_zero ih (hd n))

theorem normalize_aux {A : ℕ → Array4 H V ℚ} (hd : ∀ n, (A n).det ≠ 0) (n : ℕ) :
    (scale A n • A n) * (scale A (n+1) • (A n).adjugate) = 1 := by
  rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, smul_smul]
  have h : scale A n * (scale A (n+1) * (A n).det) = 1 := by
    conv_lhs => rw [mul_comm (scale A n), mul_assoc, mul_comm (A n).det, scale]
    exact inv_mul_cancel₀ (mul_ne_zero (scale_ne hd n) (hd n))
  rw [mul_assoc, h, one_smul]

theorem normalized (f : R →+* S) (g : R →+* ℚ) (hg : Function.Injective g)
    {A : Array4 H V R} (h : f.mapMatrix A = 1) :
    ∃ T D : ℕ → Array4 H V ℚ, T 0 = g.mapMatrix A ∧
      (∀ n, T n * D n = 1) ∧ (∀ n, T (n+1) = vertical (D n)) := by
  let B := fun n => g.mapMatrix (steps A n)
  have hd : ∀ n, (B n).det ≠ 0 := by
    intro n
    dsimp [B]
    rw [← g.map_det]
    exact (map_ne_zero_iff g hg).mpr (nonsingular f h n)
  refine ⟨fun n => scale B n • B n, fun n => scale B (n+1) • (B n).adjugate,
    ?_, normalize_aux hd, ?_⟩
  · simp [scale, B, steps]
  · intro n
    have e : B (n+1) = vertical (B n).adjugate := by
      simp only [B, steps, next, vertical_map, g.map_adjugate]
    change scale B (n+1) • B (n+1) = _
    rw [e]
    rfl

theorem integral_iteration (f : ℤ →+* S) {A : Array4 H V ℤ} (h : f.mapMatrix A = 1) :
    ∃ T D : ℕ → Array4 H V ℚ, T 0 = (Int.castRingHom ℚ).mapMatrix A ∧
      (∀ n, T n * D n = 1) ∧ (∀ n, T (n+1) = vertical (D n)) :=
  normalized f (Int.castRingHom ℚ) (by exact_mod_cast Int.cast_injective (α := ℚ)) h

end V88.Dual
