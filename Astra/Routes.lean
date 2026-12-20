module

public import Astra.Digits

/-!
# Which changes are available in two Gray steps?

The two signs in different positions can be chosen independently.
A double step in a single position is allowed as well. The excluded
syndromes form a copy of the additive group of the field.
-/
@[expose] public section

namespace Astra.Preparata
open Finset
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [CharP K 2] {j : ℕ}

def Move (z : Check K) : Prop :=
  (∃ h, z = extra h) ∨ (∃ a b, a ≠ b ∧ z = column a - column b) ∨
    (∃ a b, z = column a + column b ∨ z = -(column a + column b))

theorem zeroMove (s y : K) : Move (0,⟨s,y⟩) := by
  by_cases hs : s = 0
  · subst s; exact Or.inl ⟨y,rfl⟩
  let b := y/s
  have inv : s*b=y := mul_div_cancel₀ _ hs
  have ne : s+b ≠ b := fun h => hs (add_right_cancel (h.trans (zero_add b).symm))
  refine Or.inr (Or.inl ⟨s+b,b,ne,?_⟩)
  rw [sub_eq_add_neg]
  apply Prod.ext
  · change 0 = (1:ZMod 4)+ -1
    decide
  apply Digit.ext
  · change s=s+b+b
    rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]
  · change y = 0+(0+b^2)+(s+b)*b
    rw [zero_add,zero_add,add_mul,inv,add_left_comm,←sq,CharTwo.add_self_eq_zero,add_zero]

theorem twoMove [Fintype K] (ord : Fintype.card K = 2^(2*j+1)) (s y : K) :
    Move (2,⟨s,y⟩) := by
  right;right
  suffices h : ∃ a b : K, s = a+b ∧ (y = a*b ∨ y = a*b+s^2) by
    obtain ⟨a,b,e,p⟩ := h
    subst s
    refine ⟨a,b,?_⟩
    rcases p with h|h
    · left
      apply Prod.ext
      · change (2:ZMod 4)=1+1;decide
      apply Digit.ext
      · rfl
      · change y = 0+0+a*b; simp [h]
    · right
      apply Prod.ext
      · change (2:ZMod 4)= -(1+1);decide
      apply Digit.ext
      · rfl
      · change y = 0+0+a*b+(a+b)^2; simp [h]
  by_cases hs : s=0
  · subst s
    let x := y^(2^(2*j))
    have h : x^2=y := by
      unfold x
      rw [←pow_mul,←pow_succ,←ord,FiniteField.pow_card]
    exact ⟨x,x,(CharTwo.add_self_eq_zero _).symm,Or.inl (h.symm.trans (sq x))⟩
  obtain ⟨x,h⟩ := halfTrace ord (y/s^2)
  have e : y/s^2*s^2=y := div_mul_cancel₀ _ (pow_ne_zero _ hs)
  have prod : (s*x)*(s+s*x)=(x^2+x)*s^2 := by ring
  refine ⟨s*x,s+s*x,by rw [add_left_comm,CharTwo.add_self_eq_zero,add_zero],?_⟩
  rcases h with p|p
  · left;rw [prod,p,e]
  · right;rw [prod,p,add_mul,e,one_mul,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem locate [Fintype K] (ord : Fintype.card K = 2^(2*j+1)) (z : Check K) :
    ∃ t ∈ targets K, Move (z-t) := by
  rcases z with ⟨k,s,y⟩
  have pick : ∀ a : ZMod 4, ∃ t : ZMod 4, (t=0 ∨ t=1) ∧ (a-t=0 ∨ a-t=2) := by decide
  obtain ⟨t,choice,d⟩ := pick k
  refine ⟨(t,0),?_,?_⟩
  · rcases choice with rfl|rfl <;> simp [targets]
  change Move (k-t, (⟨s,y⟩ : Digit K) - 0)
  rw [sub_zero]
  rcases d with d|d
  · rw [d];exact zeroMove _ _
  · rw [d];exact twoMove ord _ _

end
end Astra.Preparata
