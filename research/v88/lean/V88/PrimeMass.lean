import V88.TwoEnds
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Data.Nat.Factorization.Basic

/-! The two endpoints with the actual natural radical used in the
AAC statement. These lemmas start at the finite sum over prime divisors. -/
namespace V88.Mark
open Finset Real Filter Topology UniqueFactorizationMonoid
noncomputable section

def curve (u : ℕ) (d : ℝ) :=
  ∑ p ∈ u.primeFactors, log p * kernel (u.factorization p) d

lemma logs_radical (u : ℕ) :
    ∑ p ∈ u.primeFactors, log (p:ℝ) = log ((radical u : ℕ) : ℝ) := by
  rw [Nat.radical_eq_prod_primeFactors,Nat.cast_prod,Real.log_prod]
  intro p hp
  exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne'

lemma logs_value {u : ℕ} (h : 0 < u) :
    ∑ p ∈ u.primeFactors, log (p:ℝ) * (u.factorization p:ℝ) = log (u:ℝ) := by
  have he : (u:ℝ) = ∏ p ∈ u.primeFactors, (p:ℝ)^u.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization h.ne'
  have hn (p : ℕ) (hp : p ∈ u.primeFactors) : (p:ℝ)^u.factorization p ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Nat.pos_of_mem_primeFactors hp).ne')
  calc
    _ = ∑ p ∈ u.primeFactors, log ((p:ℝ)^u.factorization p) := by
      apply sum_congr rfl
      intro i _
      rw [Real.log_pow,mul_comm]
    _ = _ := by rw [← Real.log_prod hn,← he]

theorem radical_end (u : ℕ) :
    Tendsto (curve u) (𝓝[>] 0) (𝓝 (log ((radical u : ℕ) : ℝ) * log 2)) := by
  rw [← logs_radical, sum_mul]
  unfold curve
  apply tendsto_finsetSum
  intro p hp
  have h : 0 < u.factorization p := Nat.pos_of_ne_zero
    (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  exact (near (k := (u.factorization p:ℝ)) (by exact_mod_cast h)).const_mul _

theorem height_end {u : ℕ} (h : 0 < u) :
    Tendsto (fun d => 4*d*curve u d) atTop (𝓝 (log (u:ℝ))) := by
  rw [← logs_value h]
  unfold curve
  simp_rw [mul_sum]
  apply tendsto_finsetSum
  intro p _
  simp_rw [mul_left_comm _ (log (p:ℝ))]
  exact (far _).const_mul _

end
end V88.Mark
