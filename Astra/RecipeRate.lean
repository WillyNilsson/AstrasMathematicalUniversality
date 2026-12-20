module

public import Astra.RecipeCost

/-!
# An obstruction to improving the order of the nominal price

Along n = 3 · 2^k the exact price exceeds one by at least
log(log n)/(10 log n). This concerns the price n(n-1)/t², before
any improvement in the count of centers. It says nothing about the
optimal covering density.
-/
@[expose] public section

namespace Astra.Recipe
open Real Filter Asymptotics
noncomputable section

variable {w t a n k : ℕ}

def exactPrice (n t : ℕ) : ℝ := ((n:ℝ)*(n-1))/(t:ℝ)^2
def ballPrice (n t : ℕ) : ℝ := ((n:ℝ)^2+n+2)/(t:ℝ)^2

theorem comparePrice (n t : ℕ) : exactPrice n t ≤ ballPrice n t :=
  div_le_div_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem log_lower_ratio (a b : ℝ) (ap : 0 < a) (bp : 0 < b) :
    1-b/a ≤ log a-log b := by
  rw [←log_div ap.ne' bp.ne']
  simpa only [inv_div] using log_lower (a/b) (by positivity)

theorem compareExact (tp : 0 < t) (lt : t < n) : cost n t ≤ exactPrice n t - 1 := by
  have np := tp.trans lt
  have order : (t:ℝ)+1 ≤ n := by exact_mod_cast lt
  rw [cost_ratio tp np]
  apply le_trans (log_le_sub_one_of_pos (by positivity))
  apply sub_le_sub _ le_rfl
  rw [exactPrice]
  have tr : 0 < (t:ℝ) := by positivity
  field_simp
  linarith only [order]

theorem squareLog (b : ℝ) (bp : 1 ≤ b) :
    log b / (10*b) ≤ (√b)⁻¹ ∧ log b / (10*b) ≤ 1/3 := by
  have pos : 0 < b := by linarith
  have sp := sqrt_pos_of_pos pos
  have x := log_le_sub_one_of_pos sp
  rw [log_sqrt pos.le] at x
  constructor
  · rw [← one_div,div_le_div_iff₀ (by positivity) sp]
    nlinarith only [mul_le_mul_of_nonneg_right x sp.le,sq_sqrt pos.le,pos,sp]
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [log_le_sub_one_of_pos pos,pos]

theorem budgetFloor {b e x : ℝ} (bp : 1 < b) (xp : b+1/4 ≤ x)
    (low : log b / 2 * (x-b) ≤ x*e) : log b / (10*b) ≤ e := by
  have bt : 0 < b := by linarith
  have xp' : 0 < x := by linarith
  have aux : x ≤ 5*b*(x-b) := by
    nlinarith only [bp,xp,mul_nonneg (sub_nonneg.mpr bp.le)
      (sub_nonneg.mpr xp)]
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ xp'
  linarith only [mul_le_mul_of_nonneg_left aux (log_pos bp).le,
    mul_le_mul_of_nonneg_left low bt.le]

theorem Builds.rateFloor (p : Builds w t a) (fit : w ≤ n)
    (off : n=3*2^k) (large : 16 ≤ n) :
    log (log n) / (10 * log n) ≤ cost n t := by
  have np : 0 < n := by omega
  have tp := p.bounds.1
  have tn := p.bounds.2.1.trans fit
  have bp : 1 < log (n:ℝ) := by linarith [Astra.Hamming.logLarge large]
  have v := squareLog (log n) bp.le
  by_cases small : t ≤ 2^(k+1)
  · apply v.2.trans
    have low := log_lower_ratio n t (by positivity) (by positivity)
    have bd : 3*(t:ℝ) ≤ 2*n := by
      exact_mod_cast (show 3*t ≤ 2*n by rw [off];rw [pow_succ] at small;omega)
    unfold cost
    have up : (t:ℝ)/n ≤ 2/3 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)];linarith
    linarith
  have bits : k+2 ≤ a := by
    by_contra! h
    exact small (p.bounds.2.2.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have gap : 4*n ≤ 3*2^a := by
    have step := Nat.pow_le_pow_right (by decide : 0 < 2) bits
    rw [pow_add] at step
    rw [off];omega
  have distance : log (n:ℝ)+1/4 ≤ (a:ℝ)*log 2 := by
    have h := log_lower_ratio ((2:ℝ)^a) n (by positivity) (by positivity)
    rw [log_pow] at h
    have cap : (n:ℝ)/2^a ≤ 3/4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have y : 4*(n:ℝ) ≤ 3*2^a := by exact_mod_cast gap
      linarith
    linarith
  rcases le_total (√(log (n:ℝ)))⁻¹ (cost n t) with big|e
  · exact v.1.trans big
  have pos : 0 < log (n:ℝ) := by linarith
  have prior := cost_mono (tp.trans_le p.bounds.2.1) fit t
  have bd := p.logBudget (inv_pos.mpr (sqrt_pos_of_pos pos)) (prior.trans e)
  rw [inv_inv,log_sqrt pos.le,loss] at bd
  apply budgetFloor bp distance
  have h := log_le_log (show (0:ℝ)<t by positivity) (show (t:ℝ) ≤ n by exact_mod_cast tn)
  have f := (log_pos (by norm_num : (1:ℝ)<2)).le
  linarith only [bd,mul_le_mul_of_nonneg_left h (log_pos bp).le,
    mul_le_mul_of_nonneg_left prior (mul_nonneg (Nat.cast_nonneg a) f)]

theorem Builds.nominalFloor (p : Builds w t a) (fit : w ≤ n)
    (off : n=3*2^k) (large : 16 ≤ n) :
    1 + log (log n) / (10 * log n) ≤ exactPrice n t ∧
    1 + log (log n) / (10 * log n) ≤ ballPrice n t := by
  have low := p.rateFloor fit off large
  have bp : 1 < log (n:ℝ) := by linarith [Astra.Hamming.logLarge large]
  have lt : t < n := lt_of_le_of_ne (p.bounds.2.1.trans fit) (by
    intro eq
    rw [eq,cost,sub_self] at low
    have pos := log_pos bp
    have u : 0 < log (n:ℝ) := by linarith
    exact (by positivity : 0 < log (log (n:ℝ))/(10*log n)).not_ge low)
  have e := low.trans (compareExact p.bounds.1 lt)
  constructor <;> linarith only [e,comparePrice n t]

/-- Infinitely often every recipe fitting the length has at least this
much nominal excess. No assertion about a minimum over codes. -/
theorem nominalOften :
    ∃ᶠ n : ℕ in atTop, ∀ w t a : ℕ, Builds w t a → w ≤ n →
      1 + log (log n) / (10*log n) ≤ exactPrice n t ∧
      1 + log (log n) / (10*log n) ≤ ballPrice n t := by
  apply frequently_atTop.2
  intro b
  have large := Nat.lt_two_pow_self (n:=b+16)
  refine ⟨3*2^(b+16),by omega,?_⟩
  intro w t a p fit
  exact p.nominalFloor fit rfl (by omega)

end
end Astra.Recipe
