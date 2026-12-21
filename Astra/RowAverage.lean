module

public import Astra.Sequential

/-!
# An exponential bound for a single row

Average over the possible new labels, setting the weight to zero if
the collision budget is already exceeded. A separate first moment
bound will keep at least half the assignments within the budget.
-/
@[expose] public section

namespace Astra.Hamming.Sequential
open Finset Green40Leaders Green40Record Real
open scoped Classical
noncomputable section

variable {m d q r e u P a : ℕ} {Y : Type} [AddCommGroup Y] {c : Fin m → Y}
  {S : Finset (Fin m)} {i : Fin m} {y : Y} {F : Finset (Finset (Fin m))}

theorem charge_le {b j : ℕ} {z : ℝ} (hz : 0 ≤ z) (le : b ≤ j) :
    charge z q j ≤ charge z q b := by
  by_cases lt : j < q
  · rw [charge,ite_eq_left lt,charge,ite_eq_left (show b < q by omega)]
    exact exp_le_exp.mpr (sub_le_sub_left (mul_le_mul_of_nonneg_left (by exact_mod_cast le) hz) _)
  rw [charge,ite_eq_right lt]
  exact charge_nn _ _ _

def row (z : ℝ) (d q e : ℕ) (c : Fin m → Y) (S : Finset (Fin m)) (y : Y) :=
  if collisions d c S ≤ e then charge z q (best (d+1) q c S y) else 0

def penalty (d m q e : ℕ) := e+q*(d+1)*(m-1).choose (d-1)

theorem row_step {z : ℝ} (hz : 0 ≤ z) (hi : i ∉ S) (d q e : ℕ) (c : Fin m → Y) (y : Y)
    (ok : collisions d c S ≤ e) :
    ∃ A : Finset Y, S.card.choose d ≤ A.card + penalty d m q e ∧
      ∀ v, row z d q e (Function.update c i v) (insert i S) y ≤
        if v ∈ A then exp (-z) * row z d q e c S y else row z d q e c S y := by
  classical
  have good := ok
  obtain ⟨F,pack,hF⟩ := attain (d+1) q c S y
  refine ⟨_,pack.many good,?_⟩
  intro v
  unfold row
  rw [ite_eq_left good,←hF]
  by_cases next : collisions d (Function.update c i v) (insert i S) ≤ e
  · rw [ite_eq_left next]
    have h := charge_le (q:=q) hz (pack.retain hi v).le
    split
    · next mem =>
      by_cases small : F.card < q
      · exact (charge_le hz (pack.grow hi small mem)).trans (charge_step z _ _)
      have zero : charge z q F.card = 0 := ite_eq_right small
      rw [zero] at h
      rw [zero,mul_zero]
      exact h
    · exact h
  · rw [ite_eq_right next]
    split
    · exact mul_nonneg (exp_pos _).le (charge_nn _ _ _)
    · exact charge_nn _ _ _

variable [Fintype Y]

theorem avg_decay {z p w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) {A : Finset Y}
    (many : p*Fintype.card Y ≤ A.card) :
    (∑ v, if v ∈ A then exp (-z) * w else w) ≤
      exp (-(decay z p)) * (Fintype.card Y * w) := by
  have loss : z/(1+z) ≤ 1 - exp (-z) := by
    have h := one_div_le_one_div_of_le (by positivity : 0 < 1+z)
      (by rw [add_comm];exact add_one_le_exp z : 1+z ≤ exp z)
    simp only [one_div] at h
    rw [exp_neg,show z/(1+z)=1-(1+z)⁻¹ by field_simp;ring]
    linarith
  calc
    _ = ↑(Fintype.card Y)*w - (1-exp (-z)) * (↑A.card*w) := by
      have h : (∑ v, if v ∈ A then w else 0) = ↑A.card*w := by
        rw [←sum_filter];simp
      rw [←h,show ↑(Fintype.card Y)*w=(∑ _ : Y, w) by simp,mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      split <;> ring
    _ ≤ ↑(Fintype.card Y)*w - (z/(1+z))*((p*Fintype.card Y)*w) := by
      apply sub_le_sub_left
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right many hw)
        (by positivity : 0 ≤ z/(1+z))).trans (mul_le_mul_of_nonneg_right loss (by positivity))
    _ = (-(decay z p)+1)*(Fintype.card Y * w) := by unfold decay;ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)

def chance (d m q e k P : ℕ) := ((k.choose d:ℝ) - penalty d m q e)/P

theorem row_mean {z : ℝ} (hz : 0 ≤ z) (hi : i ∉ S) (d q e : ℕ) (c : Fin m → Y) (y : Y) :
    ∑ v, row z d q e (Function.update c i v) (insert i S) y ≤
      exp (-(decay z (chance d m q e S.card (Fintype.card Y)))) *
        (Fintype.card Y * row z d q e c S y) := by
  by_cases good : collisions d c S ≤ e
  · obtain ⟨A,many,step⟩ := row_step hz hi d q e c y good
    apply (sum_le_sum (s:=univ) (fun v _ => step v)).trans
    apply avg_decay hz
    · rw [row,ite_eq_left good];exact charge_nn _ _ _
    rw [chance,div_mul_cancel₀ _ (by exact_mod_cast (Fintype.card_pos (α:=Y)).ne'),
      sub_le_iff_le_add]
    exact_mod_cast many
  · have zero (v : Y) : row z d q e (Function.update c i v) (insert i S) y=0 :=
      ite_eq_right (fun h => good ((collisions_mono hi v).trans h))
    simp only [zero,sum_const_zero]
    rw [row,ite_eq_right good,mul_zero,mul_zero]


end
end Astra.Hamming.Sequential
