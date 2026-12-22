import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-sided contact construction at total mass two determines
each separate defect, including the part at primes which vary. -/
namespace V88.Contact
open Finset
noncomputable section

variable {ι : Type} [DecidableEq ι]

theorem complete (I : Finset ι) (d x err : ι → ℝ)
    (budget : ∑ i ∈ I, d i = 2)
    {t H : ℝ} (upper : ∑ i ∈ I, x i ≤ 2*H+t)
    (lower : ∀ i ∈ I, d i*H ≤ x i + err i)
    (i : ι) (hi : i ∈ I) :
    x i ≤ d i*H + t + ∑ j ∈ I.erase i, err j := by
  have he := sum_le_sum (s := I.erase i) (f := fun j => d j*H)
    (g := fun j => x j+err j) (fun j hj => lower j (mem_erase.mp hj).2)
  rw [← sum_mul,sum_add_distrib] at he
  rw [← sum_erase_add _ x hi] at upper
  have hd := sum_erase_add I d hi
  rw [budget] at hd
  rw [show ∑ j ∈ I.erase i, d j = 2-d i by linarith] at he
  linarith

theorem uniform (I : Finset ι) (d x : ι → ℝ)
    (budget : ∑ i ∈ I, d i = 2)
    {ε : ℝ} (pos : 0 ≤ ε) (upper : ∑ i ∈ I, x i ≤ 2+ε)
    (lower : ∀ i ∈ I, d i ≤ x i + ε)
    (i : ι) (hi : i ∈ I) :
    |x i-d i| ≤ I.card*ε := by
  have u := complete I d x (fun _ => ε) budget (t := ε) (H := 1)
    (by simpa) (fun j hj => by simpa using lower j hj) i hi
  have c := card_erase_add_one hi
  have hc : ((I.erase i).card : ℝ)+1 = I.card := by exact_mod_cast c
  simp only [sum_const,nsmul_eq_mul,mul_one] at u
  rw [abs_le,← hc]
  constructor
  · have h : 0 ≤ ((I.erase i).card : ℝ)*ε := mul_nonneg (Nat.cast_nonneg _) pos
    linarith [lower i hi]
  linarith

theorem spare {t : ℝ} (lo : 0 ≤ t) (hi : t ≤ 2) :
    ∃ x y : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ t+x+y=2 := by
  refine ⟨1-t/2,1-t/2,?_⟩
  constructor
  · linarith
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

omit [DecidableEq ι] in
theorem clipped (I : Finset ι) (a c b : ι → ℝ)
    (hc : ∀ i ∈ I, 0 ≤ c i ∧ c i ≤ a i)
    (hb : ∀ i ∈ I, 0 ≤ b i ∧ b i ≤ c i) :
    (∑ i ∈ I, (a i-b i)) =
      (∑ i ∈ I, (a i-c i))+(∑ i ∈ I, (c i-b i)) ∧
    0 ≤ ∑ i ∈ I, (c i-b i) ∧ 0 ≤ ∑ i ∈ I, (a i-c i) := by
  refine ⟨?_, sum_nonneg (fun i hi => sub_nonneg.mpr (hb _ hi).2),
    sum_nonneg (fun i hi => sub_nonneg.mpr (hc _ hi).2)⟩
  rw [← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end
end V88.Contact
