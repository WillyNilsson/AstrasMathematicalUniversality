import V88.Retention

/-! Any nonnegative sequence satisfying the fusion inequalities gives
a gain of one bit at index one. -/

namespace V88.Fusion

variable (b : ℕ → ℝ)

theorem tail_differences (conc : ∀ i, b i + b (i+2) ≤ 2*b (i+1)) (i n : ℕ) :
    b (i+n+1) - b (i+n) ≤ b (i+1) - b i := by
  induction n with
  | zero => simp
  | succ n ih =>
    change b (i+n+2) - b (i+n+1) ≤ _
    linarith [conc (i+n)]

theorem rises (nonneg : ∀ i, 0 ≤ b i)
    (conc : ∀ i, b i + b (i+2) ≤ 2*b (i+1)) : Monotone b := by
  apply monotone_nat_of_le_succ
  intro i
  by_contra! h
  have est (n : ℕ) : b (i+n) ≤ b i - (n:ℝ)*(b i-b (i+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, Nat.add_succ]
      linarith [tail_differences b conc i n]
  obtain ⟨n, hn⟩ := exists_nat_gt (b i / (b i-b (i+1)))
  have ht := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  linarith [est n, nonneg (i+n)]

def total (e : ℕ → ℝ) (i : ℕ) := ((i:ℝ)+1)*e i

/-- This is (6) in fusion.md after clearing the positive denominator.
The passage from tensor prices to this inequality is a hand argument. -/
def rule (e : ℕ → ℝ) : Prop := ∀ n : ℕ,
    ((n:ℝ)+1)*e n + ((n:ℝ)+3)*e (n+2) ≤ 2*((n:ℝ)+2)*e (n+1)

theorem total_concave {e : ℕ → ℝ} (rec : rule e) (n : ℕ) :
    total e n + total e (n+2) ≤ 2*total e (n+1) := by
  simp only [total, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
  linarith [rec n]

theorem total_rises {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (rec : rule e) :
    Monotone (total e) := by
  apply rises _ _ (total_concave rec)
  exact fun n => mul_nonneg (by positivity) (he n)

theorem lower_bound {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (base : e 0 = 2)
    (rec : rule e) (n : ℕ) : 2 / ((n:ℝ)+1) ≤ e n := by
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  rw [mul_comm]
  simpa only [total, base, Nat.cast_zero, zero_add, one_mul] using
    total_rises he rec (Nat.zero_le n)

theorem three_bits {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (base : e 0 = 2)
    (rec : rule e) {price : ℝ} (sq : 2 + e 1 ≤ price) : 3 ≤ price := by
  have hn := lower_bound he base rec 1
  norm_num at hn
  linarith

theorem extremal {e : ℕ → ℝ} (he : ∀ n, 0 ≤ e n) (base : e 0 = 2)
    (rec : rule e) (sq : 2 + e 1 ≤ 3) (n : ℕ) :
    total e n = 2 := by
  have h0 : total e 0 = 2 := by simp [total, base]
  have h1 : total e 1 ≤ 2 := by
    simp only [total, Nat.cast_one]
    linarith
  induction n with
  | zero => exact h0
  | succ n ih =>
    have hd := tail_differences (total e) (total_concave rec) 0 n
    rw [zero_add, zero_add] at hd
    linarith [total_rises he rec (Nat.le_succ n)]

end V88.Fusion
