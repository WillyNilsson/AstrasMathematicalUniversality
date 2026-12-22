import V88.GateRatio
import V88.RecordInf
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A uniform precision estimate from the ordinary sum inequality.
No convergence of probability laws is needed. -/
namespace V88.Gate
open Real Filter Topology
noncomputable section

def eps (b u a : ℝ) (t : ℕ) := b*exp ((u-t*a)/b)

theorem tends_zero {b u a : ℝ} (hb : 0 < b) (ha : 0 < a) :
    Tendsto (eps b u a) atTop (𝓝 0) := by
  have hn : exp (-a/b) < 1 := Real.exp_lt_one_iff.mpr (by exact div_neg_of_neg_of_pos (by linarith) hb)
  have he := (tendsto_pow_atTop_nhds_zero_of_lt_one (exp_pos _).le hn).const_mul
    (b*exp (u/b))
  rw [mul_zero] at he
  refine he.congr' (Eventually.of_forall fun t => ?_)
  rw [eps,mul_assoc,← Real.exp_nat_mul,← Real.exp_add]
  congr 2
  ring

theorem point {b u a p q z : ℝ} (t : ℕ) (hb : 0 < b)
    (low : p ≤ z) (high : z ≤ b*log (exp (p/b)+exp (q/b)))
    (gap : q-p ≤ u-t*a) :
    p ≤ z ∧ z ≤ p+eps b u a t := by
  refine ⟨low,high.trans ?_⟩
  have e : exp (p/b)+exp (q/b) = exp (p/b)*(1+exp ((q-p)/b)) := by
    rw [mul_add,mul_one,← exp_add]
    congr 2
    ring
  rw [e,log_mul (exp_pos _).ne' (by positivity),log_exp,mul_add,
      mul_div_cancel₀ _ hb.ne',eps]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ hb.le
  have h := log_le_sub_one_of_pos (by positivity : 0 < 1 + exp ((q-p)/b))
  linarith [exp_le_exp.mpr (div_le_div_of_nonneg_right gap hb.le)]

theorem precision {x y v w e : ℝ}
    (a : x ≤ v ∧ v ≤ x+e) (b : y ≤ w ∧ w ≤ y+e) :
    |(v-w)-(x-y)| ≤ e := by
  rw [abs_le]
  constructor <;> linarith

theorem limit {f : ℕ → ℝ} {x b u a : ℝ} (hb : 0 < b) (ha : 0 < a)
    (h : ∀ t, x ≤ f t ∧ f t ≤ x+eps b u a t) :
    Tendsto f atTop (𝓝 x) := by
  have hz : Tendsto (fun t => x+eps b u a t) atTop (𝓝 x) := by
    simpa using (tends_zero (u := u) hb ha).const_add x
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun t => (h t).1) (fun t => (h t).2)

end
end V88.Gate
