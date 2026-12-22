import V88.RayChannel

/-! The squared binomial polynomials have a monotone ratio.
This controls coincidences of different cuts on a two-point family. -/
namespace V88.Mixture
open Finset
noncomputable section

def weight (s j : ℕ) := (s.choose j : ℝ)^2

def binom (s : ℕ) (u : ℝ) :=
  ∑ j ∈ range (s+1), weight s j * u^j

theorem binom_pos (s : ℕ) {u : ℝ} (hu : 0 < u) : 0 < binom s u := by
  apply sum_pos _ nonempty_range_add_one
  intro i hi
  have he := Nat.choose_pos (Nat.le_of_lt_succ (mem_range.mp hi))
  unfold weight
  positivity

theorem cross_choose {s i j : ℕ} (h : j ≤ i) :
    weight s i * weight (s+1) j ≤ weight (s+1) i * weight s j := by
  have e : s.choose i * (s+1).choose j ≤ (s+1).choose i * s.choose j := by
    apply le_of_mul_le_mul_right _ (by omega : 0 < s+1)
    calc
      _ = (s.choose i * (s+1)) * (s+1).choose j := by ring
      _ = (s+1).choose i * ((s+1).choose j * (s+1-i)) := by
        rw [Nat.choose_mul_succ_eq]
        ring
      _ ≤ (s+1).choose i * ((s+1).choose j * (s+1-j)) := by gcongr
      _ = _ := by rw [← Nat.choose_mul_succ_eq]; ring
  unfold weight
  rw [← mul_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast e) _

theorem cross_power {i j : ℕ} (h : j ≤ i) {u v : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) :
    u^j*v^i ≤ u^i*v^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add,pow_add,← mul_assoc,mul_right_comm (u^j) (u^k)]
  have := hv.trans hu
  gcongr

theorem ratio (s : ℕ) {u v : ℝ} (hv : 0 ≤ v) (hu : v ≤ u) :
    binom s u * binom (s+1) v ≤ binom (s+1) u * binom s v := by
  let I := range (s+1+1)
  let D := fun i j => weight (s+1) i*u^i * (weight s j*v^j) -
    weight s i*u^i * (weight (s+1) j*v^j)
  have he {i j : ℕ} (h : j ≤ i) : 0 ≤ D i j + D j i := by
    convert mul_nonneg (sub_nonneg.mpr (cross_choose (s := s) h))
      (sub_nonneg.mpr (cross_power h hv hu)) using 1
    unfold D
    ring
  have h0 : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, (D i j + D j i) := by
    refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
    rcases le_total j i with e|e
    · exact he e
    · rw [add_comm]; exact he e
  have eq (z : ℝ) : ∑ j ∈ I, weight s j*z^j = binom s z := by
    simp [I,sum_range_succ,weight,binom]
  have hD : ∑ i ∈ I, ∑ j ∈ I, D i j =
      binom (s+1) u * binom s v - binom s u * binom (s+1) v := by
    unfold D
    simp_rw [sum_sub_distrib,← mul_sum,← sum_mul,eq]
    rfl
  simp_rw [sum_add_distrib] at h0
  rw [sum_comm (f := fun i j => D j i),hD] at h0
  linarith

def positiveMode (s : ℕ) (u : ℝ) := binom s u * (1-u)⁻¹ ^ s

theorem positiveMode_pos (s : ℕ) {u : ℝ} (h : 0 < u) (h' : u < 1) :
    0 < positiveMode s u :=
  mul_pos (binom_pos s h) (pow_pos (inv_pos.mpr (sub_pos.mpr h')) _)

theorem strict_ratio {u v : ℝ} (hv : 0 < v) (hu : v < u) (h : u < 1) :
    StrictMono fun s => positiveMode s u / positiveMode s v := by
  apply strictMono_nat_of_lt_succ
  intro s
  rw [div_lt_div_iff₀ (positiveMode_pos s hv (hu.trans h))
    (positiveMode_pos (s+1) hv (hu.trans h))]
  have e : (1-v)⁻¹ < (1-u)⁻¹ := by
    simpa only [one_div] using
      one_div_lt_one_div_of_lt (by linarith : 0 < 1-u) (by linarith : 1-u < 1-v)
  have eu := inv_pos.mpr (by linarith : 0 < 1-u)
  have ev := inv_pos.mpr (by linarith : 0 < 1-v)
  have b := binom_pos s (hv.trans hu)
  have c := binom_pos (s+1) hv
  have k := mul_lt_mul_of_pos_right (lt_of_lt_of_le
    (mul_lt_mul_of_pos_left e (mul_pos b c))
    (mul_le_mul_of_nonneg_right (ratio s hv.le hu.le) eu.le))
    (mul_pos (pow_pos eu s) (pow_pos ev s))
  unfold positiveMode
  rw [pow_succ,pow_succ]
  convert k using 1 <;> ring

end
end V88.Mixture
