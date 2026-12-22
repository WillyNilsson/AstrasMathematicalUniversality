import V88.FirstTilt

/-! The two harmless classes are separated with two different tests.
First discard many high letters, then discard few principal letters. -/
namespace V88.ReverseCut
open Finset Real
noncomputable section

variable {I S : Type} [Fintype I] [DecidableEq I] [CommRing S]

def few (I : Type) [Fintype I] [DecidableEq I] (a b : ℝ) : Finset (I → Fin 3) :=
  {w | (count w 2 : ℝ) < Fintype.card I*b ∧ (count w 0 : ℝ) < Fintype.card I*a}
def many (I : Type) [Fintype I] [DecidableEq I] (a b : ℝ) : Finset (I → Fin 3) :=
  {w | (count w 2 : ℝ) < Fintype.card I*b ∧ Fintype.card I*a ≤ (count w 0 : ℝ)}

theorem split (x : I → Fin 3 → S) (a b : ℝ) :
    (∏ i, (x i 0+x i 1+x i 2)) =
     (∑ w ∈ many I a b, part x w) + (∑ w ∈ few I a b, part x w) +
       ∑ w, if ⌈Fintype.card I*b⌉₊ ≤ count w 2 then part x w else 0 := by
  have t := Fintype.prod_sum x
  simp only [Fin.sum_univ_three] at t
  rw [t,many,few, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases h : (count w 2:ℝ) < Fintype.card I*b
  · rcases lt_or_ge (count w 0:ℝ) ((Fintype.card I:ℝ)*a) with h'|h'
    · simp [Nat.ceil_le,h,h.not_ge,h',h'.not_ge,part]
    · simp [Nat.ceil_le,h,h.not_ge,h',h'.not_gt,part]
  · simp [Nat.ceil_le,h,le_of_not_gt h,part]

def factor (f : Fin 3 → ℝ) (a b x y : ℝ) := exp (-(a*x+b*y))*pressure f x y

theorem upper_few (I : Type) [Fintype I] [DecidableEq I] (f : Fin 3 → ℝ)
    (h : ∀ i, 0 ≤ f i) (a b : ℝ) {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    (∑ w ∈ few I a b, mass f w) ≤ (factor f a b x y)^Fintype.card I := by
  apply tilted f h
  intro w hw
  simp only [few, mem_filter, mem_univ, true_and] at hw
  unfold earned
  rw [mul_add,← mul_assoc,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonpos_right hw.2.le hx)
    (mul_le_mul_of_nonpos_right hw.1.le hy)

theorem upper_many (I : Type) [Fintype I] [DecidableEq I] (f : Fin 3 → ℝ)
    (h : ∀ i, 0 ≤ f i) (a b : ℝ) {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ 0) :
    (∑ w ∈ many I a b, mass f w) ≤ (factor f a b x y)^Fintype.card I := by
  apply tilted f h
  intro w hw
  simp only [many, mem_filter, mem_univ, true_and] at hw
  unfold earned
  rw [mul_add,← mul_assoc,← mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right hw.2 hx)
    (mul_le_mul_of_nonpos_right hw.1.le hy)

end
end V88.ReverseCut
