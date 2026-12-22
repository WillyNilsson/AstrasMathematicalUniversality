import V88.ShortBox
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Eliminate an integral high error and a small real error after a
bounded nontrivial integer relation. Use only its own denominators. -/
namespace V88.Short
open Finset
noncomputable section

lemma integer_lo (d : ℤ) (hd : d ≠ 0) : (1:ℝ) ≤ |(d:ℝ)| := by
  have h := abs_pos.mpr hd
  exact_mod_cast (show 1 ≤ |d| by omega)

theorem gap {C M E : ℝ} {d z : ℤ} {P : ℕ}
    (hC : 1 ≤ C) (hP : 0 < P) (hM : 2*C*P ≤ M)
    (hd : |(d:ℝ)| ≤ C) (hE : |E| ≤ 1/2)
    (he : (P:ℝ) * d = M*z + P*E) : d = 0 := by
  have hp : (0:ℝ) < P := by exact_mod_cast hP
  by_cases hz : z = 0
  · rw [hz,Int.cast_zero,mul_zero,zero_add] at he
    rw [← mul_left_cancel₀ hp.ne' he] at hE
    by_contra hn
    linarith [integer_lo d hn]
  · have hm : 0 ≤ M := le_trans (by positivity) hM
    have hu : M ≤ |(P:ℝ)*(d:ℝ) - P*E| := by
      rw [he,add_sub_cancel_right,abs_mul,abs_of_nonneg hm]
      exact le_mul_of_one_le_right hm (integer_lo z hz)
    have ht := hu.trans (abs_sub _ _)
    rw [abs_mul,abs_mul,abs_of_pos hp] at ht
    exfalso
    nlinarith [mul_le_mul_of_nonneg_left hd hp.le,mul_le_mul_of_nonneg_left hE hp.le]

variable {I : Type} [Fintype I]

theorem eliminate {C M E : ℝ} (hC : 1 ≤ C) (he : 0 ≤ E) (he' : C*E ≤ 1/2)
    (a z : I → ℤ) (v e : I → ℝ) (q : I → ℕ)
    (hq : ∀ i, 0 < q i) (hM : 2*C*↑(∏ i, q i) ≤ M)
    (ha : (∑ i, |(a i:ℝ)|) ≤ C)
    (hc : ∑ i, (a i:ℝ) * v i = 0)
    (h : ∀ i, (q i:ℝ)*(1-v i) = M*(z i:ℝ)+e i)
    (herr : ∀ i, |e i| ≤ E) : ∑ i, a i = 0 := by
  let P := ∏ i, q i
  have hp : 0 < P := Finset.prod_pos fun i _ => hq i
  choose b hb using fun i => (Finset.dvd_prod_of_mem q (mem_univ i) : q i ∣ P)
  let d := ∑ i, a i
  let Z := ∑ i, a i * (b i:ℤ) * z i
  let W := ∑ i, (a i:ℝ) * (e i / q i)
  have heq : (P:ℝ) * d = M*Z + P*W := by
    calc
      _ = ∑ i, (a i:ℝ)*(P*(1-v i)) := by
        simp only [mul_sub,mul_one,← mul_assoc,Finset.sum_sub_distrib]
        simp_rw [mul_comm _ (P:ℝ),mul_assoc]
        rw [← mul_sum,← mul_sum,hc,mul_zero,sub_zero]
        simp [d]
      _ = _ := by
        unfold Z W
        push_cast
        rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro i _
        have hb' : (P:ℝ) = (q i:ℝ) * (b i:ℝ) := by exact_mod_cast hb i
        have hn : (q i:ℝ) ≠ 0 := by exact_mod_cast (hq i).ne'
        rw [hb',show (q i:ℝ) * b i * (1-v i) = (b i:ℝ)*(M*z i+e i) by
          rw [← h i]; ring]
        field_simp
  have hw : |W| ≤ 1/2 := by
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ i, |(a i:ℝ)| * E := by
        apply Finset.sum_le_sum
        intro i _
        have hu : 1 ≤ (q i:ℝ) := by exact_mod_cast hq i
        rw [abs_mul,abs_div,abs_of_nonneg (by positivity : 0 ≤ (q i:ℝ))]
        exact mul_le_mul_of_nonneg_left
          ((div_le_self (abs_nonneg _) hu).trans (herr i)) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right ha he).trans he'
  have hd : |(d:ℝ)| ≤ C := by
    rw [show (d:ℝ) = ∑ i, (a i:ℝ) by simp [d]]
    exact (Finset.abs_sum_le_sum_abs _ _).trans ha
  exact gap hC hp hM hd hw heq

end
end V88.Short
