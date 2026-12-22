import V88.PrecisionRead
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators

/-! One sample identifies a polynomial of bounded degree with
bounded rational coefficients. The denominators need not be given. -/
namespace V88.Padding
open Polynomial Finset
noncomputable section

def grid (L x : ℝ) : Prop :=
  ∃ (d : ℕ) (a : ℤ), 0 < d ∧ (d:ℝ) ≤ L ∧ x*d = a

theorem grid_gap {L x y : ℝ} (hx : grid L x) (hy : grid L y) (ne : x ≠ y) :
    1/L^2 ≤ |x-y| := by
  obtain ⟨d,a,p,r,h⟩ := hx
  obtain ⟨e,b,q,s,k⟩ := hy
  have hp : (0:ℝ) < d := by exact_mod_cast p
  have hq : (0:ℝ) < e := by exact_mod_cast q
  have hl := hp.trans_le r
  have eq : (x-y)*((d:ℝ)*e) = ((a*e-b*d:ℤ):ℝ) := by
    push_cast
    rw [← h,← k]
    ring
  have u : a*e-b*d ≠ (0:ℤ) := by
    intro bad
    rw [bad,Int.cast_zero] at eq
    exact (mul_ne_zero (sub_ne_zero.mpr ne) (mul_pos hp hq).ne') eq
  have low : (1:ℝ) ≤ |((a*e-b*d:ℤ):ℝ)| := by exact_mod_cast Int.one_le_abs u
  rw [← eq,abs_mul,abs_of_pos (mul_pos hp hq)] at low
  rw [div_le_iff₀ (by positivity),sq]
  exact low.trans (mul_le_mul_of_nonneg_left (mul_le_mul r s hq.le hl.le) (abs_nonneg _))

theorem sample_eq (Q : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    packed Q n f = ∑ i ∈ range n, f i*(1/Q)^i := by
  induction n generalizing f with
  | zero => simp [packed]
  | succ n ih =>
    rw [packed,ih,sum_range_succ',div_eq_mul_inv,sum_mul]
    simp only [pow_zero,mul_one,pow_succ]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

theorem one_reading {n : ℕ} {Q A L : ℝ} (big : 2 ≤ Q) (ha : 0 ≤ A)
    (room : 8*A ≤ (1/L^2)*Q)
    (f g : ℝ[X]) (low : f.natDegree < n) (lo' : g.natDegree < n)
    (hf : ∀ i, |f.coeff i| ≤ A ∧ grid L (f.coeff i))
    (hg : ∀ i, |g.coeff i| ≤ A ∧ grid L (g.coeff i))
    {z : ℝ}
    (obs : 4*Q^n*|f.eval (1/Q)-z| < 1/L^2)
    (obs' : 4*Q^n*|g.eval (1/Q)-z| < 1/L^2) :
    f=g := by
  have hp : 0 < Q := by linarith
  have cl : 2*Q^n*|packed Q n f.coeff - packed Q n g.coeff| < 1/L^2 := by
    rw [sample_eq,sample_eq,← eval_eq_sum_range' low,← eval_eq_sum_range' lo']
    have sub := abs_sub (f.eval (1/Q)-z) (g.eval (1/Q)-z)
    rw [sub_sub_sub_cancel_right] at sub
    linarith [mul_le_mul_of_nonneg_left sub (pow_nonneg hp.le n)]
  have he := separated big ha room n f.coeff g.coeff
    (fun i => (hf i).1) (fun i => (hg i).1) (fun i => grid_gap (hf i).2 (hg i).2) cl
  ext i
  rcases lt_or_ge i n with h|h
  · exact he i h
  rw [coeff_eq_zero_of_natDegree_lt (low.trans_le h),
    coeff_eq_zero_of_natDegree_lt (lo'.trans_le h)]

end
end V88.Padding
