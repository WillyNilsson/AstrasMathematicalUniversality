import V88.MassView
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! Quadratic maps on the Riemann sphere. The two branches pair
the outside of the unit disk with the inside. -/
namespace V88.View
open Finset
noncomputable section

def quadratic (c : ℂ) : Option ℂ → Option ℂ
  | none => none
  | some z => if z = c then none else some ((z-c)+(z-c)⁻¹)

def exterior (c : ℂ) : Option ℂ → Prop
  | none => True
  | some z => 1 < ‖z-c‖

theorem separate {x y : ℂ} (hx : 1 < ‖x‖) (hy : 1 < ‖y‖)
    (eq : x+x⁻¹ = y+y⁻¹) : x = y := by
  have xn : x ≠ 0 := norm_pos_iff.mp (by linarith)
  have yn : y ≠ 0 := norm_pos_iff.mp (by linarith)
  have he : (x-y)*(x*y-1) = 0 := by
    field_simp at eq
    linear_combination eq
  rcases mul_eq_zero.mp he with hz|hz
  · exact sub_eq_zero.mp hz
  have u := congrArg (fun z : ℂ => ‖z‖) (sub_eq_zero.mp hz)
  simp only [norm_mul,norm_one] at u
  have ht := one_lt_mul_of_lt_of_le hx hy.le
  exact False.elim (ht.ne' u)

theorem injective (c : ℂ) (x y : Option ℂ)
    (hx : exterior c x) (hy : exterior c y) (eq : quadratic c x = quadratic c y) :
    x = y := by
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      have no : y ≠ c := by rintro rfl; simp [exterior] at hy; linarith
      simp [quadratic,no] at eq
  | some x =>
    have nx : x ≠ c := by rintro rfl; simp [exterior] at hx; linarith
    cases y with
    | none => simp [quadratic,nx] at eq
    | some y =>
      have ny : y ≠ c := by rintro rfl; simp [exterior] at hy; linarith
      simp only [quadratic,nx,ny,ite_eq_right,not_false_eq_true,Option.some.injEq] at eq
      exact congrArg some (sub_left_inj.mp (separate (x := x-c) (y := y-c) hx hy eq))

theorem disjoint (T : Finset ℂ) (gap : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 < ‖i-j‖)
    (i : ℂ) (hi : i ∈ T) (j : ℂ) (hj : j ∈ T) (z : Option ℂ)
    (a : ¬exterior i z) (b : ¬exterior j z) : i = j := by
  cases z with
  | none => exact (a trivial).elim
  | some z =>
    simp only [exterior,not_lt] at a b
    by_contra n
    have d := dist_triangle i z j
    rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev i z] at d
    linarith [gap i hi j hj n]

theorem disk_bound [DecidableEq (Option ℂ)] (s : Finset (Option ℂ)) (w : Option ℂ → ℝ)
    (T : Finset ℂ) (gap : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → 2 < ‖i-j‖) :
    (T.card-2:ℝ)*(∑ x ∈ s, |w x|) ≤ ∑ i ∈ T, size s w (quadratic i) := by
  classical
  exact joint s w T quadratic exterior (fun i _ => injective i) (disjoint T gap)

end
end V88.View
