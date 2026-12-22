import V88.RayMoments
import Mathlib.Tactic.NormNum

/-! Initial pieces of the three spectra. The variables are
x = b/a - 1 and the input weights include a^m. A common factor
2^m is removed from the third cut. -/
namespace V88.Mixture
open Polynomial Finset
noncomputable section

def affine (a b : ℝ) : ℝ[X] := C b * X + C a

def mode (a b : ℝ) (s : ℕ) :=
  ∑ j ∈ range (s+1), C ((s.choose j : ℝ)^2) *
    (affine a b ^ (s-j) * affine (a+1) b ^ j)

theorem mode_degree (a : ℝ) {b : ℝ} (hb : b ≠ 0) (s : ℕ) :
    (mode a b s).natDegree = s ∧ mode a b s ≠ 0 := by
  have hd (c : ℝ) : (affine c b).natDegree = 1 := by
    exact natDegree_add_C.trans (natDegree_C_mul_X _ hb)
  have he (c : ℝ) : (affine c b).leadingCoeff = b := by
    rw [leadingCoeff,hd]
    simp [affine]
  have hv (c : ℝ) : affine c b ≠ 0 := leadingCoeff_ne_zero.mp ((he c).trans_ne hb)
  have hh (j : ℕ) (hj : j ∈ range (s+1)) :
      (affine a b ^ (s-j) * affine (a+1) b ^ j).natDegree = s := by
    rw [natDegree_mul (pow_ne_zero _ (hv a)) (pow_ne_zero _ (hv (a+1))),
      natDegree_pow,natDegree_pow,hd,hd,mul_one,mul_one]
    exact Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))
  have top : (mode a b s).coeff s = (∑ j ∈ range (s+1), (s.choose j : ℝ)^2)*b^s := by
    rw [mode,finsetSum_coeff,sum_mul]
    refine sum_congr rfl fun j hj => ?_
    have hf := coeff_natDegree (p := affine a b ^ (s-j) * affine (a+1) b ^ j)
    rw [hh j hj,leadingCoeff_mul,leadingCoeff_pow,leadingCoeff_pow,he,he,← pow_add,
        Nat.sub_add_cancel (Nat.le_of_lt_succ (mem_range.mp hj))] at hf
    rw [coeff_C_mul,hf]
  have hn : (mode a b s).coeff s ≠ 0 := by
    rw [top]
    refine mul_ne_zero (ne_of_gt (sum_pos (fun j hj => ?_) nonempty_range_add_one))
      (pow_ne_zero _ hb)
    exact pow_pos (by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hj))) _
  refine ⟨natDegree_eq_of_le_of_coeff_ne_zero ?_ hn, ?_⟩
  · exact natDegree_sum_le_of_forall_le _ _ fun j hj =>
      (natDegree_C_mul_le _ _).trans (hh j hj).le
  · intro h
    simp [h] at hn

def read (m : ℕ) (I : Finset ℝ) (w : ℝ → ℝ) (t a b : ℝ) (s : ℕ) :=
  ∑ x ∈ I, w x * value x t ^ m * (mode a b s).eval (x / value x t)

theorem prefixes (m : ℕ) (I : Finset ℝ) (w : ℝ → ℝ)
    (hi : I.Nonempty) (size : I.card ≤ m+1)
    (pos : ∀ i ∈ I, -1 < i) (full : ∀ i ∈ I, w i ≠ 0)
    {r u v : ℕ}
    (first : ∀ s < r, read m I w 0 1 1 s = 0)
    (second : ∀ s < u, read m I w 1 1 (-1) s = 0)
    (third : ∀ s < v, read m I w (1/2) (-1/2) (1/4) s = 0) :
    r + u + v < I.card := by
  have hn := (zero_budget m I w hi size pos full).1
  have aux (t a b : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) (hb : b ≠ 0)
      {d : ℕ} (h : ∀ s < d, read m I w t a b s = 0) :
      d ≤ (combo m I w).rootMultiplicity t :=
    vanish m I w t ht pos hn (mode a b) (fun s => (mode_degree a hb s).1)
      (fun s => (mode_degree a hb s).2) h
  exact lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add
    (aux 0 1 1 (by norm_num) (by norm_num) first)
    (aux 1 1 (-1) (by norm_num) (by norm_num) second))
    (aux (1/2) (-1/2) (1/4) (by norm_num) (by norm_num) third))
    (three_budget m I w hi size pos full)

end
end V88.Mixture
