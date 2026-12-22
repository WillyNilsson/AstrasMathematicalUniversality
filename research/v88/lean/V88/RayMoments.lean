import V88.PositiveRays

/-! Initial vanishing in any triangular polynomial basis forces a
root of the same or higher multiplicity for the common power sum. -/
namespace V88.Mixture
open Polynomial Finset
noncomputable section

theorem triangular (I : Finset ℝ) (u z : ℝ → ℝ) (P : ℕ → ℝ[X])
    (hd : ∀ s, (P s).natDegree = s) (hn : ∀ s, P s ≠ 0) {d : ℕ}
    (h : ∀ s < d, ∑ x ∈ I, u x * (P s).eval (z x) = 0) :
    ∀ j < d, ∑ x ∈ I, u x * z x ^ j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    have e := h _ hj
    simp_rw [eval_eq_sum_range,hd j,mul_sum] at e
    rw [sum_comm,sum_range_succ,sum_eq_zero (s := range j) (fun i hi => ?_), zero_add] at e
    · have hq : (P j).coeff j ≠ 0 := by
        simpa only [leadingCoeff,hd j] using (leadingCoeff_ne_zero.mpr (hn j))
      apply (mul_eq_zero.mp (show (P j).coeff j * (∑ x ∈ I, u x * z x ^ j) = 0 from ?_)).resolve_left hq
      rw [mul_sum]
      convert e using 1
      exact sum_congr rfl fun _ _ => by ring
    · rw [← mul_zero ((P j).coeff i),← ih i (mem_range.mp hi)
        (lt_trans (mem_range.mp hi) hj),mul_sum]
      exact sum_congr rfl fun _ _ => by ring

def value (x t : ℝ) := 1+x*t

def coeffAt (m : ℕ) (I : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) (j : ℕ) :=
  ∑ x ∈ I, w x * value x t ^ (m-j) * x ^ j

theorem expansion (m : ℕ) (I : Finset ℝ) (w : ℝ → ℝ) (t : ℝ) :
    combo m I w = ∑ j ∈ range (m+1),
      C (coeffAt m I w t j) * (X-C t)^j * (m.choose j : ℝ[X]) := by
  have he (x : ℝ) : ray x = C x * (X-C t) + C (value x t) := by
    simp only [ray,value,map_add,map_one,map_mul]
    ring
  unfold combo coeffAt
  simp_rw [he,add_pow,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [map_sum,sum_mul,sum_mul]
  apply sum_congr rfl
  intro x _
  simp only [map_mul,map_pow,mul_pow]
  ring

theorem vanish (m : ℕ) (I : Finset ℝ) (w : ℝ → ℝ) (t : ℝ)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (pos : ∀ i ∈ I, -1 < i) (hn : combo m I w ≠ 0)
    (P : ℕ → ℝ[X]) (hd : ∀ s, (P s).natDegree = s) (hp : ∀ s, P s ≠ 0) {d : ℕ}
    (h : ∀ s < d, ∑ x ∈ I, w x * value x t ^ m * (P s).eval (x / value x t) = 0) :
    d ≤ (combo m I w).rootMultiplicity t := by
  rw [le_rootMultiplicity_iff hn,expansion m I w t]
  apply dvd_sum
  intro j hj
  by_cases small : j < d
  · have h0 := triangular I (fun x => w x * value x t ^ m) (fun x => x / value x t)
      P hd hp h j small
    have he : coeffAt m I w t j = 0 := by
      convert h0 using 1
      apply sum_congr rfl
      intro x hx
      have hv : value x t ≠ 0 := by
        simpa [value,ray] using ray_unit (pos x hx) t ht
      rw [div_pow,pow_sub₀ _ hv (Nat.le_of_lt_succ (mem_range.mp hj))]
      ring
    rw [he,map_zero,zero_mul,zero_mul]
    exact dvd_zero _
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right
    (pow_dvd_pow _ (le_of_not_gt small)) _) _

end
end V88.Mixture
