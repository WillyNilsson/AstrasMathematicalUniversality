import V88.SmithFour
import V88.SixHeight

/-! Bound the effect of overlapping factors on each of the three
prime sums without assuming that a change of basis is invertible at 2. -/
namespace V88.SixPoint
open Finset
noncomputable section

theorem cut_bounds {m s : ℕ} (hm : 0 < m) (hs : 0 < s) (hg : m.gcd s ∣ 2) :
    rad m + τ * rad s - τ * ht 2 ≤ cut m s ∧ cut m s ≤ rad m + τ * ht s := by
  have sub : s.primeFactors ∩ m.primeFactors ⊆ ({2} : Finset ℕ) := by
    intro p hp
    obtain ⟨l,r⟩ := mem_inter.mp hp
    obtain ⟨pr,ps,_⟩ := Nat.mem_primeFactors.mp l
    have d := (Nat.dvd_gcd (Nat.mem_primeFactors.mp r).2.1 ps).trans hg
    exact mem_singleton.mpr ((Nat.dvd_prime Nat.prime_two).mp d |>.resolve_left pr.ne_one)
  have h1 : (∑ p ∈ s.primeFactors ∩ m.primeFactors, ht p) ≤ ht 2 := by
    simpa using sum_le_sum_of_subset_of_nonneg (f := ht) sub
      (by intro i hi _; simp only [mem_singleton] at hi; subst i; exact ht_nonneg (by decide))
  have h2 : 0 ≤ ∑ p ∈ s.primeFactors ∩ m.primeFactors, ht p :=
    sum_nonneg fun _ hp => ht_nonneg (Nat.pos_of_mem_primeFactors (mem_inter.mp hp).1)
  have e := sum_inter_add_sum_sdiff s.primeFactors m.primeFactors ht
  rw [← show rad s = ∑ p ∈ s.primeFactors, ht p from (Mark.logs_radical s).symm] at e
  rw [cut_eq hm hs]
  constructor
  · have l : rad s - ht 2 ≤ ∑ p ∈ s.primeFactors \ m.primeFactors, ht p := by linarith
    linarith [mul_le_mul_of_nonneg_left l τ_pos.le]
  · have l : (∑ p ∈ s.primeFactors \ m.primeFactors, ht p) ≤ ht s := by linarith [rad_le hs]
    exact add_le_add_right (mul_le_mul_of_nonneg_left l τ_pos.le) _

theorem gcd_same {a b : ℕ} (co : Nat.Coprime a b) :
    a.gcd (a+2*b) ∣ 2 := by
  have h := Nat.gcd_dvd_left a (a+2*b)
  exact (Nat.Coprime.coprime_dvd_left h co).dvd_of_dvd_mul_right
    ((Nat.dvd_add_right h).mp (Nat.gcd_dvd_right _ _))

theorem gcd_diff {a b : ℕ} (co : Nat.Coprime a b) (le : a ≤ b) :
    (a+b).gcd (b-a) ∣ 2 := by
  have c : Nat.Coprime (a+b) a := Nat.coprime_self_add_left.mpr co.symm
  have h := Nat.gcd_dvd_left (a+b) (b-a)
  apply (Nat.Coprime.coprime_dvd_left h c).dvd_of_dvd_mul_right
  rw [show 2*a = a+b-(b-a) by omega]
  exact Nat.dvd_sub h (Nat.gcd_dvd_right _ _)

def total (a b : ℕ) := cut a (a+2*b) + cut b (2*a+b) + cut (a+b) (b-a)

theorem total_bounds {a b : ℕ} (ha : 0 < a) (lt : a < b) (co : Nat.Coprime a b) :
    rad (A a b) + τ * rad (B a b) - 3 * τ * ht 2 ≤ total a b ∧
    total a b ≤ rad (A a b) + τ * (3*ht (a+b)+2*ht 2) := by
  have hb : 0 < b := by omega
  have hc : 0 < a+b := by omega
  have hd : 0 < b-a := by omega
  have hx : 0 < a+2*b := by omega
  have hy : 0 < 2*a+b := by omega
  obtain ⟨l1,u1⟩ := cut_bounds ha hx (gcd_same co)
  obtain ⟨l2,u2⟩ := cut_bounds hb hy (by rw [Nat.add_comm (2*a) b]; exact gcd_same co.symm)
  obtain ⟨l3,u3⟩ := cut_bounds hc hd (gcd_diff co lt.le)
  unfold total A B
  rw [rad_abc co]
  constructor
  · have h : rad ((a+2*b)*(2*a+b)*(b-a)) ≤ rad (a+2*b) + rad (2*a+b) + rad (b-a) :=
      (rad_mul _ _).trans (add_le_add_left (rad_mul _ _) _)
    linarith [mul_le_mul_of_nonneg_left h τ_pos.le]
  · have h : ht (a+2*b) + ht (2*a+b) + ht (b-a) ≤ 3*ht (a+b)+2*ht 2 := by
      have h1 := ht_mono hx (show a+2*b ≤ 2*(a+b) by omega)
      have h2 := ht_mono hy (show 2*a+b ≤ 2*(a+b) by omega)
      rw [ht_mul (by decide) hc] at h1 h2
      linarith [ht_mono hd (show b-a ≤ a+b by omega)]
    linarith [mul_le_mul_of_nonneg_left h τ_pos.le]

end
end V88.SixPoint
