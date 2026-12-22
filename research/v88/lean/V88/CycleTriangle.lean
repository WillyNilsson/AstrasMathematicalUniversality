import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Three edges of a triangle of local mixture weights. The gaps
are the exact two-site matrix gaps at spacing three and rate one. -/
namespace V88.Cycle
open Real

noncomputable section

def edge₁ (x : ℝ × ℝ) : Prop := 0 ≤ x.1 ∧ x.1 ≤ 1 ∧ x.2 = 0
def edge₂ (x : ℝ × ℝ) : Prop := 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1+x.2 = 1
def edge₃ (x : ℝ × ℝ) : Prop := x.1 = 0 ∧ 0 ≤ x.2 ∧ x.2 ≤ 1

theorem triangle :
    (∃ x, edge₁ x ∧ edge₂ x) ∧ (∃ x, edge₂ x ∧ edge₃ x) ∧ (∃ x, edge₃ x ∧ edge₁ x) ∧
    ¬∃ x, edge₁ x ∧ edge₂ x ∧ edge₃ x := by
  refine ⟨⟨(1,0),by simp [edge₁,edge₂]⟩,⟨(0,1),by simp [edge₂,edge₃]⟩,
    ⟨(0,0),by simp [edge₃,edge₁]⟩,?_⟩
  rintro ⟨x,⟨_,_,a⟩,⟨_,_,b⟩,⟨c,_,_⟩⟩
  linarith

def d₂ := 3 * log (16/9)
def d₃ := 3 * log (27/14)

theorem exact_gaps : 2*log 2 < d₂ ∧ 2*log 2 < d₃ := by
  have p := log_lt_log (show (0:ℝ) < 2^2 by norm_num)
    (show (2:ℝ)^2 < (16/9)^3 by norm_num)
  have q := log_lt_log (show (0:ℝ) < 2^2 by norm_num)
    (show (2:ℝ)^2 < (27/14)^3 by norm_num)
  rw [log_pow,log_pow] at p q
  exact ⟨by simpa [d₂] using p,by simpa [d₃] using q⟩

theorem rankings (x : ℝ × ℝ) :
    (edge₁ x → d₃*x.2-log 2 < 0) ∧
    (edge₂ x → 2*log 2-d₂*x.1-d₃*x.2 < 0) ∧
    (edge₃ x → d₂*x.1-log 2 < 0) := by
  have h := log_pos (show (1:ℝ) < 2 by norm_num)
  refine ⟨fun p => by simp [p.2.2,h],?_,fun p => by simp [p.1,h]⟩
  rintro ⟨a,b,c⟩
  have t := mul_lt_mul_of_pos_right (lt_min exact_gaps.1 exact_gaps.2)
    (show 0 < x.1+x.2 by linarith)
  have u := mul_le_mul_of_nonneg_right (min_le_left d₂ d₃) a
  have v := mul_le_mul_of_nonneg_right (min_le_right d₂ d₃) b
  linarith [congrArg (fun y : ℝ => 2*log 2*y) c]

end
end V88.Cycle
