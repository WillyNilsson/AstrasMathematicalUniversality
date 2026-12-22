import Mathlib.Analysis.Calculus.LocalExtr.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Ring

/-! Rolle's theorem with multiplicities on an interval, after
dividing by a power of a polynomial which has no zero there. -/
namespace V88.Mixture
open Polynomial Finset
noncomputable section

def diff (p q : ℝ[X]) (m : ℕ) : ℝ[X] :=
  derivative p * q - C (m:ℝ) * p * derivative q

theorem mult_drop {p q : ℝ[X]} {m : ℕ} (h : diff p q m ≠ 0) (x : ℝ) :
    p.rootMultiplicity x - 1 ≤ (diff p q m).rootMultiplicity x := by
  rw [le_rootMultiplicity_iff h]
  have e := rootMultiplicity_sub_one_le_derivative_rootMultiplicity p x
  have a := (pow_dvd_pow (X-C x) e).trans (pow_rootMultiplicity_dvd (derivative p) x)
  have b := (pow_dvd_pow (X-C x) (Nat.sub_le (p.rootMultiplicity x) 1)).trans
    (pow_rootMultiplicity_dvd p x)
  exact dvd_sub (dvd_mul_of_dvd_left a q)
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right b _) _)

theorem between {p q : ℝ[X]} {x y : ℝ} (m : ℕ) (hxy : x < y)
    (hx : p.IsRoot x) (hy : p.IsRoot y)
    (hq : ∀ t ∈ Set.Icc x y, q.eval t ≠ 0) :
    ∃ z ∈ Set.Ioo x y, (diff p q (m+1)).IsRoot z := by
  let f := (fun u => p.eval u) / (fun u => (q^(m+1)).eval u)
  have hf (u : ℝ) (hu : u ∈ Set.Icc x y) : (q^(m+1)).eval u ≠ 0 := by
    rw [eval_pow]
    exact pow_ne_zero _ (hq u hu)
  obtain ⟨z,hz,he⟩ := exists_deriv_eq_zero (f := f) hxy
    (p.continuousOn.div (q^(m+1)).continuousOn hf)
    (by simp [f,show p.eval x = 0 from hx,show p.eval y = 0 from hy])
  have hi := Set.Ioo_subset_Icc_self hz
  have d := ((p.hasDerivAt z).div ((q^(m+1)).hasDerivAt z) (hf z hi)).deriv
  unfold f at he
  rw [d,div_eq_zero_iff] at he
  have e := he.resolve_right (pow_ne_zero _ (hf z hi))
  rw [derivative_pow, Nat.add_sub_cancel, eval_mul, eval_mul, eval_C,
      eval_pow, eval_pow, pow_succ] at e
  refine ⟨z,hz,?_⟩
  apply (mul_eq_zero.mp (show q.eval z ^ m * (diff p q (m+1)).eval z = 0 from ?_)).resolve_left
    (pow_ne_zero _ (hq z hi))
  simp only [diff,eval_sub,eval_mul,eval_C]
  convert e using 1
  ring

theorem lower_length {p q : ℝ[X]} {m : ℕ} (h : diff p q (m+1) ≠ 0)
    (hq : ∀ t ∈ Set.Icc (0:ℝ) 1, q.eval t ≠ 0)
    (S : Finset ℝ) (hs : ∀ t ∈ S, t ∈ Set.Icc (0:ℝ) 1) :
    ∃ T : Finset ℝ, (∀ t ∈ T, t ∈ Set.Icc (0:ℝ) 1) ∧
      ∑ t ∈ S, p.rootMultiplicity t ≤
        (∑ t ∈ T, (diff p q (m+1)).rootMultiplicity t) + 1 := by
  classical
  let d := diff p q (m+1)
  let A := S.filter fun t => 0 < p.rootMultiplicity t
  let B := d.roots.toFinset.filter fun t => t ∈ Set.Icc (0:ℝ) 1
  have ha (t : ℝ) (ht : t ∈ A) := hs t (mem_filter.mp ht).1
  have hp (t : ℝ) (ht : t ∈ A) : 0 < p.rootMultiplicity t := (mem_filter.mp ht).2
  have hn : A.card ≤ (B \ A).card + 1 := by
    refine card_le_sdiff_of_interleaved fun x hx y hy hxy _ => ?_
    have hxy' := Set.Icc_subset_Icc (ha x hx).1 (ha y hy).2
    obtain ⟨z,hz,he⟩ := between m hxy (rootMultiplicity_pos'.mp (hp x hx)).2
      (rootMultiplicity_pos'.mp (hp y hy)).2 (fun t ht => hq t (hxy' ht))
    exact ⟨z,mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots h).mpr he),
       hxy' (Set.Ioo_subset_Icc_self hz)⟩,hz⟩
  have hn' : #(B \ A) ≤ ∑ t ∈ B \ A, d.rootMultiplicity t := by
    rw [card_eq_sum_ones]
    refine sum_le_sum fun t ht => ?_
    exact (rootMultiplicity_pos h).mpr ((mem_roots h).mp
      (Multiset.mem_toFinset.mp (mem_filter.mp (mem_sdiff.mp ht).1).1))
  refine ⟨A ∪ (B \ A), fun t ht => ?_, ?_⟩
  · rcases mem_union.mp ht with hh|hh
    · exact ha _ hh
    · exact (mem_filter.mp (mem_sdiff.mp hh).1).2
  have hs' : ∑ t ∈ A, p.rootMultiplicity t = ∑ t ∈ S, p.rootMultiplicity t :=
    sum_filter_of_ne fun _ _ ht => Nat.pos_of_ne_zero ht
  rw [← hs',sum_union disjoint_sdiff,add_assoc]
  calc
    _ ≤ ∑ t ∈ A, (d.rootMultiplicity t + 1) := by
      exact sum_le_sum fun t _ => Nat.sub_le_iff_le_add.mp (mult_drop h t)
    _ = (∑ t ∈ A, d.rootMultiplicity t) + A.card := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_left (hn.trans (Nat.add_le_add_right hn' 1)) _

end
end V88.Mixture
