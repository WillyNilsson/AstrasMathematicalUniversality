import V88.RayGate
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! Precision is measured before dividing the local price by r. -/
namespace V88.Stable
open Real V88.Stable.Tree
noncomputable section

theorem finite {n r a b w W s y p : ℝ} (hn : 0 ≤ n) (hr : 0 < r)
    (pa : 0 ≤ a) (hw : 0 ≤ w) (cap : w ≤ W)
    (loss : s-p ≤ a*n) (deep : r*(a*n+2*(W*log 2)) < b)
    (test : comparison w s y p (b/r)) :
    s ≤ y+a*n+W*log 2 := by
  have t := mul_le_mul_of_nonneg_right cap (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  rcases gate hw (mul_nonneg pa hn) loss test with e|e
  · linarith
  rw [mul_comm] at deep
  linarith [(lt_div_iff₀ hr).mpr deep]

theorem margin {a c r W ε : ℝ}
    (_pos : 0 < r) (room : a < ε) (wide : r*a < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      r*(a*n+2*(W*log 2)) < c*n ∧ a*n+W*log 2 ≤ ε*n := by
  obtain ⟨N,l⟩ := exists_nat_gt (2*r*(W*log 2)/(c-r*a))
  obtain ⟨M,k⟩ := exists_nat_gt ((W*log 2)/(ε-a))
  refine ⟨max N M,fun n h => ?_⟩
  have u : (N:ℝ) ≤ n := by exact_mod_cast (max_le_iff.mp h).1
  have v : (M:ℝ) ≤ n := by exact_mod_cast (max_le_iff.mp h).2
  have z := (div_lt_iff₀ (sub_pos.mpr wide)).mp (l.trans_le u)
  have f := (div_lt_iff₀ (sub_pos.mpr room)).mp (k.trans_le v)
  constructor <;> linarith

variable {ι : Type*}

theorem threshold {a c r W ε : ℝ} {f p : ι → ℝ}
    (pa : 0 ≤ a) (pos : 0 < r) (room : a < ε) (wide : r*a < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : Tree ι, ∀ w y b : ℝ,
      0 ≤ w → w ≤ W → c*n ≤ b → charge f (fun i => f i - p i) t ≤ a*n →
      comparison w (val f t) y (val p t) (b/r) → val f t ≤ y+ε*n := by
  obtain ⟨N,h⟩ := margin (W := W) pos room wide
  refine ⟨N,fun n hn t w y b hw cap big small test => ?_⟩
  have low := (loss (f := f) (p := p) (fun _ => le_rfl) t).trans small
  have l := finite (Nat.cast_nonneg n) pos pa hw cap low ((h n hn).1.trans_le big) test
  linarith [(h n hn).2]

end
end V88.Stable
