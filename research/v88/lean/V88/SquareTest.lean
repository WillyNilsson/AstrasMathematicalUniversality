import V88.BlockSum

/-! Conditional price theorem for the binary crossing problem. These finite
inequalities are obtained by the geometric constructions in transverse.md
and binarydual.md. They do not assume any arithmetic comparison. -/

noncomputable section

open Real

namespace V88.Fusion

def width (n : ℕ) : ℝ := 2*((n:ℝ)+1)

def residual (F : ℕ → ℕ → ℝ) (m n : ℕ) : ℝ := F m n - width n * log ((m:ℝ)+1)

/-- At each degree m+1, the diagonal blocks have sizes m+1 and m+3.
The auxiliary and copying costs in the final argument are given separately. -/
theorem finite_blocks {F : ℕ → ℕ → ℝ} {m n : ℕ} {G : ℝ}
    (aux : G ≤ F (m+1) n + (width n + 2*extra n)*log 2)
    (test : words (width n) (F m n) (F (m+2) n) (G + 4*extra n*log 2)) :
    ((m:ℝ)+1)*residual F m n + ((m:ℝ)+3)*residual F (m+2) n ≤
      2*((m:ℝ)+2)*residual F (m+1) n + (12*((m:ℝ)+2)*log 2)*extra n := by
  have hw : 0 < width n := by unfold width; positivity
  have a : 0 < (m:ℝ)+1 := by positivity
  have b : 0 < (m:ℝ)+3 := by positivity
  have he := weighted hw a b test
  rw [show (m:ℝ)+1+(m+3) = 2*(m+2) by ring, log_mul (by norm_num) (by positivity)] at he
  have h := mul_le_mul_of_nonneg_left aux (show (0:ℝ) ≤ 2*(m+2) by positivity)
  unfold residual
  rw [Nat.cast_add, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
    show (m:ℝ)+2+1 = m+3 by ring, show (m:ℝ)+1+1 = m+2 by ring]
  linarith

theorem crossing_bound (F G : ℕ → ℕ → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (base : ∀ n, F 0 n = 2*L)
    (move : ∀ m n k, n ≤ k →
      F m k ≤ F m n + (width k-width n)*log ((m:ℝ)+1))
    (cut : ∀ m n : ℕ, width n * log ((m:ℝ)+1) - 2*L*extra n ≤ F m n)
    (aux : ∀ m n, G m n ≤ F (m+1) n + (width n + 2*extra n)*log 2)
    (test : ∀ m n, words (width n) (F m n) (F (m+2) n) (G m n + 4*extra n*log 2))
    (n : ℕ) : width n * log 2 + L ≤ F 1 n := by
  have hz (k : ℕ) : residual F 0 k = 2*L := by simp [residual, base]
  have hm (m : ℕ) : Antitone (residual F m) := by
    intro i j hij
    unfold residual
    linarith [move m i j hij]
  have hc (m k : ℕ) : -(2*L)*extra k ≤ residual F m k := by
    unfold residual
    linarith [cut m k]
  have he := gain hL hz hm hc
    (fun m => ⟨_, fun k => finite_blocks (aux m k) (test m k)⟩) n
  unfold residual at he
  rw [Nat.cast_one, one_add_one_eq_two] at he
  linarith

end V88.Fusion
