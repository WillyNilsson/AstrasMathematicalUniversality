module

public import Astra.Recipe

/-!
# A lower bound on the loss from discarding colors

Control the first strict reductions, then pay for all later ones
using the accumulated logarithm of the width. The invariant is
preserved by products and by raising ideal and actual sizes to powers.
-/
@[expose] public section

namespace Astra.Recipe
open Real
noncomputable section

variable {w t a v u b q s n : ℕ} {L D E : ℝ}

def Early (L D E : ℝ) : Prop :=
  ∀ ⦃w t a q : ℕ⦄, Builds w t a → 0 < q → q < t → cost w q ≤ E → (a:ℝ) < L →
    L * loss q a ≤ (a:ℝ)*(cost w q + D)

theorem shrinkCost (_p : Builds w t a) (pos : 0 < q) (shrink : q ≤ t) :
    cost w t ≤ cost w q ∧ 0 ≤ cost t q ∧ cost w q = cost w t + cost t q := by
  have b := cost_nonneg pos shrink
  have e : cost w q = cost w t + cost t q := by unfold cost;ring
  exact ⟨(le_add_of_nonneg_right b).trans e.ge,b,e⟩

theorem Builds.invariant (p : Builds w t a) (early : Early L D E)
    (dp : 0 ≤ D) (budget : cost w t ≤ E) :
    L * loss t a ≤ (a:ℝ)*(cost w t+D) := by
  induction p with
  | @seed w a size =>
    have e : loss (2^a) a = 0 := by simp [loss,log_pow]
    rw [e,mul_zero]
    exact mul_nonneg (by positivity) (add_nonneg (cost_nonneg (by positivity) size) dp)
  | @product w t a v u b left right ih jh =>
    have x := cost_nonneg left.bounds.1 left.bounds.2.1
    have y := cost_nonneg right.bounds.1 right.bounds.2.1
    rw [cost_product left right] at budget ⊢
    rw [loss_product left.bounds.1 right.bounds.1,Nat.cast_add]
    linarith only [ih (by linarith),jh (by linarith),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) y,mul_nonneg (Nat.cast_nonneg (α:=ℝ) b) x]
  | @project w t a q s v prev pos shrink _ width ih =>
    have wp := prev.bounds.1.trans_le prev.bounds.2.1
    have b := cost_project wp pos width
    have cap := b.trans budget
    obtain ⟨cheaper,nn,e⟩ := shrinkCost prev pos shrink
    have small : L * loss q a ≤ (a:ℝ)*(cost w q+D) := by
      rcases eq_or_lt_of_le shrink with eq|lt
      · rw [eq];exact ih (cheaper.trans cap)
      rcases lt_or_ge (a:ℝ) L with sm|ge
      · exact early prev pos lt cap sm
      have rule : loss q a = loss t a + cost t q := by unfold loss cost;ring
      rw [rule,e]
      linarith only [ih (cheaper.trans cap),mul_le_mul_of_nonneg_right ge nn]
    have big := small.trans (mul_le_mul_of_nonneg_left (add_le_add b (le_refl D))
      (Nat.cast_nonneg (α:=ℝ) a))
    rw [loss_project,Nat.cast_mul]
    linarith only [mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α:=ℝ) s)]

theorem log_lower (x : ℝ) (p : 0 < x) : 1 - x⁻¹ ≤ log x := by
  have h := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at h
  linarith

theorem integralLoss (p : Builds w t a) (pos : 0 < q) (lt : q < t) :
    (1:ℝ)/t ≤ cost w q := by
  have tp := p.bounds.1
  apply le_trans _ (cost_mono tp p.bounds.2.1 q)
  rw [cost_ratio pos tp]
  refine le_trans ?_ (log_lower _ (by positivity))
  rw [inv_div]
  have b : (q:ℝ)+1 ≤ t := by exact_mod_cast lt
  have tp' : (0:ℝ)<t := by positivity
  field_simp
  linarith

theorem simpleEarly (ep : 0 < E) : Early (log E⁻¹ / log 2) 0 E := by
  intro w t a q p pos lt budget low
  have tp := p.bounds.1
  have small : (1:ℝ)/t ≤ E := (integralLoss p pos lt).trans budget
  have rel : E⁻¹ ≤ (t:ℝ) := by
    rw [←one_div,div_le_iff₀ ep]
    have y := (div_le_iff₀ (by positivity : 0<(t:ℝ))).mp small
    linarith
  have h : E⁻¹ ≤ (2:ℝ)^a := rel.trans (by exact_mod_cast p.bounds.2.2)
  have f := log_le_log (inv_pos.mpr ep) h
  rw [log_pow] at f
  exact ((lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp low).not_ge f |>.elim

theorem Builds.logBudget (p : Builds w t a) (ep : 0 < E) (budget : cost w t ≤ E) :
    log E⁻¹ * loss t a ≤ a*log 2*cost w t := by
  have h := p.invariant (simpleEarly ep) le_rfl budget
  rw [add_zero,div_mul_eq_mul_div,div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))] at h
  linarith only [h]

end
end Astra.Recipe
