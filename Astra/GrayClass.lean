module

public import Astra.GrayColors

/-!
# The repair cost applies to the actual Gray construction

The words with the correct pair of first coordinates form one class.
The two signs of the zero Gray coordinate allow the two targets to
share a repair bit, even for nonlinear repairs.
-/
@[expose] public section

namespace Astra.Preparata
open Finset Astra.Hamming
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [CharP K 2] [Fintype K] {n l j : ℕ}

def coreBits (f : Place K n l) : Finset (Fin n) :=
  univ.image fun ab : K × Bool => f (.inl ab)

def inClass (w p : Check K) : Prop :=
  (w.1-p.1=0 ∨ w.1-p.1=1) ∧ p.2.low = w.2.low

def classSet (f : Place K n l) (g : Word l → K) (w : Check K) :=
  univ.filter (fun x => inClass w (colorSum f g x))

omit [Field K] [CharP K 2] in
theorem coreSize (f : Place K n l) : (coreBits f).card = 2*Fintype.card K := by
  rw [coreBits,card_image_of_injective]
  · simp [mul_comm]
  exact fun _ _ h => Sum.inl.inj (f.injective h)

omit [Fintype K] [CharP K 2] in
theorem splitSigns (a : K) (p w : Check K) :
    (if inClass w (p+column a) then 1 else 0 : ℕ) +
      (if inClass w (p+ -column a) then 1 else 0) =
      if a=w.2.low-p.2.low then 1 else 0 := by
  have eq : p.2.low+a=w.2.low ↔ a=w.2.low-p.2.low := by
    rw [add_comm,eq_sub_iff_add_eq]
  have both : ∀ u v : ZMod 4,
      (if v-(u+1)=0 ∨ v-(u+1)=1 then 1 else 0 : ℕ) +
        (if v-(u+ -1)=0 ∨ v-(u+ -1)=1 then 1 else 0)=1 := by decide
  simp only [inClass,Prod.fst_add,Prod.snd_add,Prod.fst_neg,Prod.snd_neg,low_add,
    low_neg,column,eq]
  by_cases e : a=w.2.low-p.2.low
  · simp only [e,and_true,ite_true];exact both p.1 w.1
  · simp [e]

theorem classCore (f : Place K n l) (g : Word l → K) (w : Check K) :
    CoreClass (coreBits f) (classSet f g w) := by
  intro x
  let value := fun i => bit (classSet f g w) (toggle x i)
  have both (a : K) : ∑ b : Bool, value (f (.inl (a,b))) =
      if a=w.2.low-(colorSum f g x).2.low then 1 else 0 := by
    obtain ⟨⟨b,h⟩,⟨c,k⟩⟩ := signedGain f g x a
    have ne : b ≠ c := by
      rintro rfl
      have u : column a = -column a := add_left_cancel (h.symm.trans k)
      have v : (1:ZMod 4) = -1 := congrArg Prod.fst u
      contradiction
    have eq : (univ : Finset Bool) = {b,c} := by cases b <;> cases c <;> first | contradiction | decide
    rw [eq,sum_pair ne]
    simp only [value,bit,classSet,mem_filter,mem_univ,true_and,h,k]
    exact splitSigns a _ _
  have inj : Function.Injective (fun ab : K × Bool => f (.inl ab)) :=
    fun _ _ h => Sum.inl.inj (f.injective h)
  change ∑ i ∈ coreBits f, value i = 1
  rw [coreBits,sum_image inj.injOn,Fintype.sum_prod_type]
  simp only [both]
  simp

theorem memberClass (f : Place K n l) (g : Word l → K) (w : Check K) :
    (univ.filter (fun x => w - colorSum f g x ∈ targets K)) ⊆ classSet f g w := by
  intro x hx
  obtain ⟨t,ht,eq⟩ : ∃ t ∈ targets K, w-colorSum f g x=t :=
    ⟨_,(mem_filter.mp hx).2,rfl⟩
  have e : w=t+colorSum f g x := sub_eq_iff_eq_add.mp eq
  simp only [targets,mem_insert,mem_singleton] at ht
  rcases ht with rfl|rfl <;> simp [classSet,inClass,e]

theorem adjacentPrep (ord : Fintype.card K = 2^(2*j+1)) (colors : TwoColors (l+1) K)
    (fit : 2*Fintype.card K+l ≤ n) :
    ∃ (I : Finset (Fin n)) (H C : Finset (Word n)), I.card=2*Fintype.card K ∧ CoreClass I H ∧
      C ⊆ H ∧ Exact 2 C ∧ C.card*(2*Fintype.card K)^2 ≤ 2*2^n := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=(K × Bool) ⊕ Fin l) (β:=Fin n)
    (by simpa [mul_comm] using fit)
  obtain ⟨g,full⟩ := colors.adjacent
  obtain ⟨w,price⟩ := cheapShift (fun x => -colorSum f g x) (targets K)
  rw [checkCard,wordCard] at price
  refine ⟨_,_,_,coreSize f,classCore f g (-w),memberClass f g (-w),colorExact ord f full (-w),?_⟩
  have small : (targets K).card ≤ 2 := (card_insert_le _ _).trans_eq (by simp)
  have h := price.trans (Nat.mul_le_mul_left _ small)
  have eq : (univ.filter (fun x => -w - colorSum f g x ∈ targets K)) =
      univ.filter (fun x => -colorSum f g x - w ∈ targets K) := by
    ext x;simp only [mem_filter];rw [show -w - colorSum f g x = -colorSum f g x - w by abel]
  rw [eq,show (2*Fintype.card K)^2 = 4*Fintype.card K^2 by ring,mul_comm 2 (2^n)]
  convert h using 3
  ext x;simp

end
end Astra.Preparata
