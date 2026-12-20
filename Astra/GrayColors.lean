module

public import Astra.TwoColors

/-!
# Attaching an arbitrary coloring to the Gray core

Each exceptional high digit can be reached in the tail at distance
one or two. In the first case a step at the zero field element toggles
the target while preserving both field digits.
-/
@[expose] public section

namespace Astra.Preparata
open Finset Astra.Hamming
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [CharP K 2] [Fintype K] {n l j : ℕ}

abbrev Place (K : Type) (n l : ℕ) := Layout K (Fin l) n

def tailWord (f : Place K n l) (x : Word n) : Word l := fun i => x (f (.inr i))

def colorSum (f : Place K n l) (g : Word l → K) (x : Word n) : Check K :=
  checksum f (fun _ => 0) x + extra (g (tailWord f x))

theorem mainGain (f : Place K n l) (g : Word l → K) (x : Word n) (a : K)
    (i : Bool) (z : Check K) (gain :
      grayChange a (x (f (.inl (a,false)))) (x (f (.inl (a,true)))) i = readGray f x a+z) :
    colorSum f g (toggle x (f (.inl (a,i)))) = colorSum f g x + z := by
  have tail : tailWord f (toggle x (f (.inl (a,i)))) = tailWord f x := by
    funext k
    exact toggleOff _ (f.injective.ne (by simp))
  rw [colorSum,colorSum,tail,mainFlip _ _ _ a i z gain,add_right_comm]

theorem signedGain (f : Place K n l) (g : Word l → K) (x : Word n) (a : K) :
    (∃ i : Bool, colorSum f g (toggle x (f (.inl (a,i)))) = colorSum f g x + column a) ∧
    (∃ i : Bool, colorSum f g (toggle x (f (.inl (a,i)))) = colorSum f g x + -column a) := by
  obtain ⟨⟨i,p⟩,⟨k,q⟩⟩ := graySteps a (x (f (.inl (a,false)))) (x (f (.inl (a,true))))
  exact ⟨⟨_,mainGain f g x a i _ p⟩,⟨_,mainGain f g x a k _ q⟩⟩

theorem colorAvailable (f : Place K n l) (g : Word l → K) (x : Word n) (a : K) :
    (∃ i, colorSum f g (toggle x i) = colorSum f g x + column a) ∧
    (∃ i, colorSum f g (toggle x i) = colorSum f g x + -column a) := by
  obtain ⟨⟨i,p⟩,⟨k,q⟩⟩ := signedGain f g x a
  exact ⟨⟨_,p⟩,⟨_,q⟩⟩

omit [Field K] [CharP K 2] [Fintype K] in
theorem tailOne (f : Place K n l) (x : Word n) (i : Fin l) :
    tailWord f (toggle x (f (.inr i))) = toggle (tailWord f x) i := by
  funext k
  simp [tailWord,toggle,unitColumn,f.injective.eq_iff]

theorem tailCheck (f : Place K n l) (x : Word n) (i : Fin l) :
    checksum f (fun _ => 0) (toggle x (f (.inr i))) = checksum f (fun _ => 0) x := by
  have eq : extra (0:K) = 0 := rfl
  rw [extraFlip,eq,add_zero]

omit [CharP K 2] [Fintype K] in
theorem extra_add (x y : K) : extra (x+y) = extra x+extra y := by
  apply Prod.ext
  · exact (zero_add _).symm
  apply Digit.ext
  · exact (zero_add _).symm
  · change x+y=x+y+0*0;ring

omit [Fintype K] in
theorem switchTarget {t : Check K} (ht : t ∈ targets K) : ∃ t' ∈ targets K,
    t-t'=column 0 ∨ t-t'= -column 0 := by
  simp only [targets,mem_insert,mem_singleton] at ht
  have e : column (0:K) = (1,0) := rfl
  rcases ht with rfl|rfl
  · exact ⟨(1,0),by simp [targets],Or.inr (by rw [e,zero_sub])⟩
  · exact ⟨0,by simp [targets],Or.inl (by rw [e,sub_zero])⟩

theorem switchStep (f : Place K n l) (g : Word l → K) (x : Word n)
    {t : Check K} (ht : t ∈ targets K) :
    ∃ (i : Bool) (t' : Check K), t' ∈ targets K ∧
      colorSum f g (toggle x (f (.inl (0,i)))) = colorSum f g x + (t-t') := by
  obtain ⟨t',ht',h⟩ := switchTarget ht
  rcases h with p|p
  · obtain ⟨i,u⟩ := (signedGain f g x 0).1
    exact ⟨i,t',ht',by rw [p];exact u⟩
  · obtain ⟨i,u⟩ := (signedGain f g x 0).2
    exact ⟨i,t',ht',by rw [p];exact u⟩

theorem colorRepair (f : Place K n l) {g : Word l → K} (full : SeesAdjacent g)
    (x : Word n) {t : Check K} (ht : t ∈ targets K) (a : K) :
    ∃ y, hammingDist x y=2 ∧ ∃ t' ∈ targets K,
      colorSum f g y = colorSum f g x + extra a + (t-t') := by
  obtain ⟨z,d,e⟩ := full (tailWord f x) (g (tailWord f x) + a)
  rcases d with d|d
  · obtain ⟨i,rfl⟩ := oneToggle d
    obtain ⟨j,t',h,p⟩ := switchStep f g (toggle x (f (.inr i))) ht
    have ne : f (.inr i) ≠ f (.inl (0,j)) := f.injective.ne (by simp)
    refine ⟨_,distinctSteps x ne,_,h,?_⟩
    rw [p,colorSum,colorSum,tailOne,tailCheck,e,extra_add,←add_assoc]
  · obtain ⟨i,k,ne,rfl⟩ := twoToggles d
    have diff : f (.inr i) ≠ f (.inr k) := f.injective.ne (by simp [ne])
    refine ⟨_,distinctSteps x diff,t,ht,?_⟩
    rw [sub_self,add_zero,colorSum,colorSum,tailOne,tailOne,tailCheck,tailCheck,e,extra_add,←add_assoc]

theorem colorExact (ord : Fintype.card K = 2^(2*j+1)) (f : Place K n l)
    {g : Word l → K} (full : SeesAdjacent g) (w : Check K) :
    Exact 2 (univ.filter (fun x => w - colorSum f g x ∈ targets K)) := by
  intro x
  obtain ⟨t,ht,step⟩ := locate ord (w - colorSum f g x)
  by_cases small : ∃ a, w - colorSum f g x - t = extra a
  · obtain ⟨a,h⟩ := small
    obtain ⟨y,d,t',ht',p⟩ := colorRepair f full x ht a
    refine ⟨y,mem_filter.mpr ⟨mem_univ _,?_⟩,d⟩
    rw [p,←h,show w-(colorSum f g x+(w-colorSum f g x-t)+(t-t'))=t' by abel]
    exact ht'
  suffices hh : ∃ y, hammingDist x y = 2 ∧
      colorSum f g y = colorSum f g x + (w - colorSum f g x - t) by
    obtain ⟨y,d,e⟩ := hh
    exact ⟨y,mem_filter.mpr ⟨mem_univ _,by rw [e,show
      w-(colorSum f g x+(w-colorSum f g x-t))=t by abel];exact ht⟩,d⟩
  rcases step.resolve_left small with ⟨a,b,ne,eq⟩|⟨a,b,d⟩
  · rw [eq,sub_eq_add_neg]
    apply twoSteps _ _ _ _ _ (fun y => (colorAvailable f g y a).1)
      (fun y => (colorAvailable f g y b).2)
    intro bad
    have same := sub_eq_zero.mp (show column a-column b=0 by rw [sub_eq_add_neg,bad])
    exact ne (congrArg (fun t : Check K => t.2.low) same)
  · have nz : column a+column b ≠ 0 := by
      intro h
      have u : (1:ZMod 4)+1=0 := congrArg Prod.fst h
      contradiction
    rcases d with d|d
    · rw [d]
      exact twoSteps _ _ _ _ nz (fun y => (colorAvailable f g y a).1)
        (fun y => (colorAvailable f g y b).1)
    · rw [d,neg_add_rev]
      exact twoSteps _ _ _ _ (by rw [←neg_add_rev];exact neg_ne_zero.mpr nz)
        (fun y => (colorAvailable f g y b).2) (fun y => (colorAvailable f g y a).2)

end
end Astra.Preparata
