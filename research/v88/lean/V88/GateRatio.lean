import V88.RecordTest
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean

/-! A strict loss at one place forces an actual yes-to-no change
on a finite record, with integer powers and one ideal order. -/
namespace V88.Gate
open Filter Topology

theorem grid {x y a : ℝ} (pos : 0 < a) (nn : 0 ≤ y) (gap : y < x) :
    ∃ r m : ℕ, 0 < r ∧ r*y < m*a ∧ m*a < r*x := by
  obtain ⟨r, hr⟩ := exists_nat_gt (a/(x-y))
  have hr' : 0 < r := by
    exact_mod_cast (div_pos pos (sub_pos.mpr gap)).trans hr
  have grow := (div_lt_iff₀ (sub_pos.mpr gap)).mp hr
  let m := ⌊(r:ℝ)*y/a⌋₊+1
  have lower : (r:ℝ)*y/a < m := by
    simpa [m] using Nat.lt_floor_add_one ((r:ℝ)*y/a)
  have upper : (m:ℝ) ≤ (r:ℝ)*y/a+1 := by
    simpa [m] using add_le_add_left (Nat.floor_le (by positivity : 0 ≤ (r:ℝ)*y/a)) (1:ℝ)
  have h := mul_le_mul_of_nonneg_right upper pos.le
  rw [add_mul,div_mul_cancel₀ _ pos.ne',one_mul] at h
  exact ⟨r,m,hr',(div_lt_iff₀ pos).mp lower,by linarith⟩

def yes (a : ℝ) (r m : ℕ) (u : ℝ) : Prop := m*a ≤ r*u

theorem flip {x y a : ℝ} (pos : 0 < a) (nn : 0 ≤ y) (gap : y < x)
    {f g : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 x)) (hg : Tendsto g atTop (𝓝 y)) :
    ∃ r m : ℕ, 0 < r ∧ ∀ᶠ t in atTop, yes a r m (f t) ∧ ¬ yes a r m (g t) := by
  obtain ⟨r,m,hr,h1,h2⟩ := grid pos nn gap
  refine ⟨r,m,hr,?_⟩
  filter_upwards [(hf.const_mul (r:ℝ)).eventually (lt_mem_nhds h2),
    (hg.const_mul (r:ℝ)).eventually (gt_mem_nhds h1)] with t h k
  exact ⟨le_of_lt h,not_le_of_gt k⟩

theorem first_loss (A : ℕ → Prop) {n : ℕ}
    (init : A 0) (last : ¬ A n) : ∃ k < n, A k ∧ ¬ A (k+1) := by
  classical
  induction n with
  | zero => contradiction
  | succ n ih =>
    by_cases h : A n
    · exact ⟨n,Nat.lt_succ_self n,h,last⟩
    obtain ⟨k,le,hk⟩ := ih h
    exact ⟨k,Nat.lt_succ_of_lt le,hk⟩

end V88.Gate
