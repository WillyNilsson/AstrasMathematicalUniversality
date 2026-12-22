import V88.VolumeWords

/-! The two-error inequality for the full power in fixed coordinates. -/
namespace V88.Volume
open Finset Matrix
noncomputable section

variable {n : ℕ}

theorem diagonal_cost (κ : ℤ) (b k l : ℕ)
    (hb : |(κ:ℝ)| ≤ 2^b) (hc : ¬ (2:ℤ)^k ∣ (1-κ)^n)
    (A E : Matrix (Words n) (Words n) ℝ) (Z : Matrix (Words n) (Words n) ℤ)
    (hA : ∀ i j, |A i j| ≤ 2^l) (hE : ∀ i j, |E i j| ≤ 1/2^k)
    (he : ∀ i j, (1:ℝ) = power n (factor κ) i j * A i j + 2^k*(Z i j:ℝ) + E i j) :
    2*k*2^n ≤ (2+n+2*(b*n))*2^n + 2*(k+l)*A.rank := by
  let V := power n (right κ)
  let W : Matrix (Words n) (Words n) ℤ := Matrix.of fun i j => -(V i j * Z i j)
  let R := V + (2:ℤ)^k • W
  let D : Matrix (Words n) (Words n) ℝ := Matrix.diagonal fun i => (row_scale κ i : ℝ)
  let B : Matrix (Words n) (Words n) ℝ := Matrix.of fun i j => (V i j : ℝ)*E i j
  have hr : R.det ≠ 0 := nonsingular R _ V W _ k (invert κ n) rfl hc
  have hh (i j : Words n) : (R i j:ℝ) = (D*A) i j + B i j := by
    have hu : (V i j:ℝ)*(power n (factor κ) i j:ℝ) = (row_scale κ i:ℝ) := by
      exact_mod_cast clear κ i j
    have ht := congrArg (fun x : ℝ => (V i j : ℝ)*x) (he i j)
    simp only [R,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,W,Matrix.of_apply,
      Int.cast_add,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_neg,
      D,Matrix.diagonal_mul,B]
    rw [← hu]
    linarith
  have h1 (i j : Words n) : |(D*A) i j| ≤ (2:ℝ)^(b*n) * 2^l := by
    rw [show (D*A) i j = (row_scale κ i:ℝ) * A i j from Matrix.diagonal_mul _ _ _ _,abs_mul]
    exact mul_le_mul (bounds κ i j hb).2 (hA i j) (abs_nonneg _) (by positivity)
  have h2 (i j : Words n) : |B i j| ≤ (2:ℝ)^(b*n)/2^k := by
    change |(V i j:ℝ)*E i j| ≤ _
    rw [abs_mul]
    simpa [div_eq_mul_inv] using
      mul_le_mul (bounds κ i j hb).1 (hE i j) (abs_nonneg _) (by positivity)
  have hD : Fintype.card (Words n) = 2^n := by simp [Words]
  apply (cost _ _ _ _ _ _ hD h1 h2 R hr hh).trans
  gcongr
  exact Matrix.rank_mul_le_right D A

end
end V88.Volume
