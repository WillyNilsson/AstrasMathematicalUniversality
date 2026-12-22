import V88.RayBudget
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Each formula determines nonnegative multiplicities from the
reference prices. They do not depend on the comparison prices. -/
namespace V88.Stable.Tree
open Finset
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem weights (f : ι → ℝ) (t : Tree ι) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ ∀ d : ι → ℝ, charge f d t = ∑ i, a i*d i := by
  classical
  induction t with
  | atom i =>
    refine ⟨fun j => if i = j then 1 else 0, fun j => by by_cases h : i = j <;> simp [h],?_⟩
    intro d
    simp [charge,ite_mul]
  | tensor t u l r =>
    obtain ⟨a,p,h⟩ := l
    obtain ⟨b,q,k⟩ := r
    refine ⟨fun i => a i + b i,fun i => add_nonneg (p i) (q i),?_⟩
    intro d
    simp only [charge,h,k,add_mul,sum_add_distrib]
  | blocks w t u l r =>
    obtain ⟨a,p,h⟩ := l
    obtain ⟨b,q,k⟩ := r
    let x := share w (val f t) (val f u)
    obtain ⟨l,r⟩ := unit w (val f t) (val f u)
    refine ⟨fun i => blend x (a i) (b i), fun i =>
      add_nonneg (mul_nonneg l (p i)) (mul_nonneg (sub_nonneg.mpr r) (q i)),?_⟩
    intro d
    simp only [x,charge,h,k,blend,add_mul,mul_assoc,sum_add_distrib,mul_sum]

end
end V88.Stable.Tree
