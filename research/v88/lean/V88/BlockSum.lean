import V88.FarTerminals

/-! A two-block estimate from the price of each word type. Parameters use
natural logarithms. We use the binomial theorem in place of Stirling. -/

noncomputable section

open Real

namespace V88.Fusion

theorem pow_bound {x : ℝ} (h : ∀ n : ℕ, x^n ≤ (n:ℝ)+1) : x ≤ 1 := by
  by_contra! hgt
  have hp : 0 < x := by linarith
  let t := √x - 1
  have ht : 0 < t := by
    have := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) hgt
    rw [Real.sqrt_one] at this
    exact sub_pos.mpr this
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / t^2)
  have hg := (div_lt_iff₀ (by positivity : 0 < t^2)).mp hn
  have pos : 0 < (n:ℝ) := lt_trans (by positivity) hn
  have lo := one_add_mul_le_pow (by linarith : -2 ≤ t) n
  have hi := pow_le_pow_left₀ (by positivity) lo 2
  rw [show 1+t = √x by unfold t; ring, ← pow_mul, mul_comm n 2, pow_mul,
    Real.sq_sqrt hp.le] at hi
  nlinarith [h n, mul_lt_mul_of_pos_left hg pos, mul_pos pos ht]

theorem sum_le_one {x y : ℝ} (h : ∀ n k : ℕ, k ≤ n →
    x^k * y^(n-k) * (n.choose k : ℝ) ≤ 1) : x+y ≤ 1 := by
  apply pow_bound
  intro n
  rw [add_pow]
  apply le_trans (Finset.sum_le_card_nsmul _ _ 1 ?_)
  · simp
  intro k hk
  exact h n k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

def words (w x y z : ℝ) : Prop :=
  ∀ n k : ℕ, k ≤ n →
    (k:ℝ)*x + ((n-k:ℕ):ℝ)*y + w * log (n.choose k) ≤ (n:ℝ)*z

theorem normalized {w x y z : ℝ} (hw : 0 < w) (h : words w x y z) :
    exp ((x-z)/w) + exp ((y-z)/w) ≤ 1 := by
  apply sum_le_one
  intro n k hk
  have ht : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hk
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
    ← Real.exp_log ht, ← Real.exp_add, Real.exp_le_one_iff]
  rw [Nat.cast_sub hk]
  have hi := h n k hk
  rw [Nat.cast_sub hk] at hi
  field_simp
  linarith

theorem tangent {w d D : ℝ} (hw : 0 < w) (hd : 0 < d) (hD : 0 < D)
    (x z : ℝ) :
    d * (x - w * log d - (z - w * log D)) ≤
      w * (D * exp ((x-z)/w) - d) := by
  have h := Real.add_one_le_exp ((x-z)/w + (log D - log d))
  rw [Real.exp_add, Real.exp_sub, Real.exp_log hD, Real.exp_log hd] at h
  field_simp at h
  linarith

theorem weighted {w x y z a b : ℝ} (hw : 0 < w) (ha : 0 < a) (hb : 0 < b)
    (h : words w x y z) :
    a * (x - w * log a) + b * (y - w * log b) ≤ (a+b) * (z - w * log (a+b)) := by
  have hs := add_pos ha hb
  have he := mul_le_mul_of_nonneg_left (normalized hw h) (mul_pos hw hs).le
  linarith [tangent hw ha hs x z, tangent hw hb hs y z]

end V88.Fusion
