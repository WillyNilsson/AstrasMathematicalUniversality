module

public import Astra.Routes
public import Astra.Neighborhood

/-!
# Realizing signed field columns by binary flips

A pair of bits goes around the four-cycle 00, 10, 11, 01.
The two possible single-coordinate changes add a column or its
negative in the additive group of checks.
-/
@[expose] public section

namespace Astra.Preparata
open Finset Astra.Hamming
open scoped Classical
noncomputable section

variable {K J : Type} [Field K] [CharP K 2] {n : ℕ}

theorem fourColumn (a : K) :
    column a + column a = -(column a + column a) := by
  apply Prod.ext
  · change (1:ZMod 4)+1= -(1+1)
    decide
  apply Digit.ext
  · rfl
  · change 0+0+a*a=0+0+a*a+(a+a)^2
    rw [CharTwo.add_self_eq_zero a,zero_pow (by decide : 2 ≠ 0),add_zero,add_zero]

def gray (a : K) (x y : ZMod 2) : Check K :=
  if x=0 then (if y=0 then 0 else -column a)
  else if y=0 then column a else column a + column a

def grayChange (a : K) (x y : ZMod 2) (i : Bool) :=
  if i then gray a x (y+1) else gray a (x+1) y

theorem graySteps (a : K) (x y : ZMod 2) :
    (∃ i : Bool, grayChange a x y i = gray a x y + column a) ∧
    (∃ i : Bool, grayChange a x y i = gray a x y + -column a) := by
  have two : ∀ z : ZMod 2, z=0 ∨ z=1 := by decide
  have add : (1:ZMod 2)+1=0 := by decide
  have step : column a+column a+column a = -column a := by
    rw [fourColumn,neg_add_rev,add_assoc,neg_add_cancel,add_zero]
  have rev : -column a + -column a = column a + column a := by
    rw [←neg_add]; exact (fourColumn a).symm
  rcases two x with rfl|rfl <;> rcases two y with rfl|rfl
  · exact ⟨⟨false,by simp [grayChange,gray]⟩,⟨true,by simp [grayChange,gray]⟩⟩
  · exact ⟨⟨true,by simp [grayChange,gray,add]⟩,⟨false,by simp [grayChange,gray,rev]⟩⟩
  · exact ⟨⟨true,by simp [grayChange,gray]⟩,⟨false,by simp [grayChange,gray,add]⟩⟩
  · exact ⟨⟨false,by simp [grayChange,gray,add,step]⟩,⟨true,by simp [grayChange,gray,add]⟩⟩

theorem bumpSum {I G : Type} [Fintype I] [AddCommGroup G]
    (i : I) (f g : I → G) (z : G)
    (same : ∀ j, j ≠ i → g j = f j) (on : g i = f i+z) :
    ∑ j, g j = (∑ j, f j)+z := by
  have rest : ∑ j ∈ univ.erase i, g j = ∑ j ∈ univ.erase i, f j :=
    sum_congr rfl fun j hj => same j (mem_erase.mp hj).1
  rw [←sum_erase_add _ g (mem_univ i),←sum_erase_add _ f (mem_univ i),rest,on,add_assoc]

theorem toggleOff (x : Word n) {i j : Fin n} (ne : i ≠ j) : toggle x i j = x j := by
  simp [toggle,unitColumn,ne]

theorem toggleOn (x : Word n) (i : Fin n) : toggle x i i = x i + 1 := by
  simp [toggle,unitColumn]

abbrev Layout (K J : Type) (n : ℕ) := ((K × Bool) ⊕ J) ↪ Fin n

def readGray (f : Layout K J n) (x : Word n) (a : K) :=
  gray a (x (f (.inl (a,false)))) (x (f (.inl (a,true))))

def readExtra (f : Layout K J n) (e : J → K) (x : Word n) (j : J) :=
  if x (f (.inr j)) = 0 then (0 : Check K) else extra (e j)

variable [Fintype K] [Fintype J]

def checksum (f : Layout K J n) (e : J → K) (x : Word n) :=
  (∑ a, readGray f x a) + ∑ j, readExtra f e x j

theorem mainFlip (f : Layout K J n) (e : J → K) (x : Word n) (a : K)
    (i : Bool) (z : Check K) (gain :
      grayChange a (x (f (.inl (a,false)))) (x (f (.inl (a,true)))) i = readGray f x a+z) :
    checksum f e (toggle x (f (.inl (a,i)))) = checksum f e x + z := by
  let y := toggle x (f (.inl (a,i)))
  have off (b : K) (ne : b ≠ a) : readGray f y b = readGray f x b := by
    have g (t : Bool) : y (f (.inl (b,t))) = x (f (.inl (b,t))) :=
      toggleOff _ (f.injective.ne (by simp [Ne.symm ne]))
    simp only [readGray,g]
  have on : readGray f y a = readGray f x a + z := by
    rw [←gain]
    have ne : f (.inl (a,false)) ≠ f (.inl (a,true)) := f.injective.ne (by simp)
    cases i
    · simp [readGray,grayChange,y,toggleOff _ ne,toggleOn]
    · simp [readGray,grayChange,y,toggleOff _ ne.symm,toggleOn]
  have more : ∑ j, readExtra f e y j = ∑ j, readExtra f e x j := by
    apply sum_congr rfl
    intro j _
    have h : y (f (.inr j)) = x (f (.inr j)) := toggleOff _ (f.injective.ne (by simp))
    simp only [readExtra,h]
  unfold checksum
  rw [bumpSum a _ _ z off on,more,add_right_comm]

theorem available (f : Layout K J n) (e : J → K) (x : Word n) (a : K) :
    (∃ i, checksum f e (toggle x i) = checksum f e x + column a) ∧
    (∃ i, checksum f e (toggle x i) = checksum f e x + -column a) := by
  obtain ⟨⟨i,p⟩,⟨j,q⟩⟩ := graySteps a (x (f (.inl (a,false)))) (x (f (.inl (a,true))))
  exact ⟨⟨_,mainFlip f e x a i _ p⟩,⟨_,mainFlip f e x a j _ q⟩⟩

theorem extraFlip (f : Layout K J n) (e : J → K) (x : Word n) (j : J) :
    checksum f e (toggle x (f (.inr j))) = checksum f e x + extra (e j) := by
  let y := toggle x (f (.inr j))
  have off (k : J) (ne : k ≠ j) : readExtra f e y k = readExtra f e x k := by
    have h : y (f (.inr k)) = x (f (.inr k)) := toggleOff _ (f.injective.ne (by simp [Ne.symm ne]))
    simp only [readExtra,h]
  have on : readExtra f e y j = readExtra f e x j + extra (e j) := by
    have cancel : extra (e j) + extra (e j) = 0 := by
      apply Prod.ext
      · exact zero_add _
      apply Digit.ext
      · exact zero_add _
      · change e j + e j + 0*0 = 0;simp [CharTwo.add_self_eq_zero]
    have bit : ∀ a : ZMod 2, a=0 ∨ a=1 := by decide
    simp only [readExtra,y,toggleOn]
    rcases bit (x (f (.inr j))) with h|h <;> simp [h,cancel,show (1:ZMod 2)+1=0 by decide]
  have more : ∑ a, readGray f y a = ∑ a, readGray f x a := by
    apply sum_congr rfl
    intro a _
    have h (t : Bool) : y (f (.inl (a,t))) = x (f (.inl (a,t))) :=
      toggleOff _ (f.injective.ne (by simp))
    simp only [readGray,h]
  unfold checksum
  rw [more,bumpSum j _ _ _ off on,add_assoc]

end
end Astra.Preparata
