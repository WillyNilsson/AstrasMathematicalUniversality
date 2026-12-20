module

public import Astra.Counting

/-!
# A two-digit additive group for the quaternary construction

The group is the length-two Witt sum over a field of characteristic
two. We need only the additive law and an odd-degree half-trace formula.
-/
@[expose] public section

namespace Astra.Preparata
open Finset
open scoped Classical
noncomputable section

@[ext] structure Digit (K : Type) where
  low : K
  high : K

variable {K : Type} [Field K] [CharP K 2] {j : ℕ}

def toPair (K : Type) : Digit K ≃ K × K where
  toFun x := (x.low, x.high)
  invFun x := ⟨x.1,x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instDigitFintype [Fintype K] : Fintype (Digit K) := Fintype.ofEquiv _ (toPair K).symm

instance : Zero (Digit K) := ⟨⟨0,0⟩⟩
instance : Add (Digit K) := ⟨fun a b => ⟨a.low+b.low,a.high+b.high+a.low*b.low⟩⟩
instance : Neg (Digit K) := ⟨fun a => ⟨a.low,a.high+a.low^2⟩⟩

omit [CharP K 2] in
@[simp] theorem low_add (a b : Digit K) : (a+b).low = a.low+b.low := rfl
omit [CharP K 2] in
@[simp] theorem high_add (a b : Digit K) :
    (a+b).high = a.high+b.high+a.low*b.low := rfl
omit [CharP K 2] in
@[simp] theorem low_zero : (0 : Digit K).low = 0 := rfl
omit [CharP K 2] in
@[simp] theorem high_zero : (0 : Digit K).high = 0 := rfl
omit [CharP K 2] in
@[simp] theorem low_neg (a : Digit K) : (-a).low = a.low := rfl
omit [CharP K 2] in
@[simp] theorem high_neg (a : Digit K) : (-a).high = a.high+a.low^2 := rfl

instance : AddCommGroup (Digit K) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by apply Digit.ext <;> simp only [low_add,high_add] <;> ring
  add_comm a b := by apply Digit.ext <;> simp only [low_add,high_add] <;> ring
  zero_add a := by apply Digit.ext <;> simp
  add_zero a := by apply Digit.ext <;> simp
  neg_add_cancel a := by
    apply Digit.ext
    · exact CharTwo.add_self_eq_zero _
    · change a.high+a.low^2+a.high+a.low*a.low=0
      rw [add_right_comm a.high,CharTwo.add_self_eq_zero,zero_add,sq,CharTwo.add_self_eq_zero]

abbrev Check (K : Type) := ZMod 4 × Digit K

def column (x : K) : Check K := (1,⟨x,0⟩)
def extra (y : K) : Check K := (0,⟨0,y⟩)
def targets (K : Type) [Field K] [CharP K 2] : Finset (Check K) := {0,(1,0)}

omit [Field K] [CharP K 2] in
theorem checkCard [Fintype K] :
    Fintype.card (Check K) = 4*(Fintype.card K)^2 := by
  rw [Fintype.card_prod,ZMod.card,Fintype.card_congr (toPair K),Fintype.card_prod,sq]

theorem halfSum (t : K) (j : ℕ) :
    ∃ x : K, (x^2)^2 + x = t^(2^(2*j+2)) + t := by
  induction j with
  | zero =>
    exact ⟨t,by norm_num [←pow_mul]⟩
  | succ j ih =>
    obtain ⟨x,h⟩ := ih
    refine ⟨x+t^(2^(2*j+2)),?_⟩
    rw [CharTwo.add_sq,CharTwo.add_sq,add_add_add_comm,h,add_right_comm]
    have e : 2*(j+1)+2 = (2*j+2)+1+1 := by omega
    rw [e,pow_succ 2 (2*j+2+1),pow_succ 2 (2*j+2),pow_mul,pow_mul]
    rw [add_left_comm (t^_) _ (t^_),CharTwo.add_self_eq_zero,add_zero]

theorem halfTrace [Fintype K] (ord : Fintype.card K = 2^(2*j+1)) (t : K) :
    ∃ x : K, x^2+x = t ∨ x^2+x = t+1 := by
  obtain ⟨x,h⟩ := halfSum t j
  rw [show 2*j+2=2*j+1+1 by omega,pow_succ 2 (2*j+1),←ord,pow_mul,FiniteField.pow_card] at h
  let y := x^2+x+t
  have fix : y^2 = y := by
    unfold y
    rw [CharTwo.add_sq,CharTwo.add_sq]
    have e : (x^2)^2 + t^2 = x+t := by
      have g := congrArg (· + (x+t^2)) h
      rw [←add_assoc,add_assoc _ x x,CharTwo.add_self_eq_zero,add_zero] at g
      calc
        _ = _ := g
        _ = t^2 + t^2 + (x + t) := by ring
        _ = x+t := by rw [CharTwo.add_self_eq_zero,zero_add]
    rw [add_right_comm,e]
    ring
  have eq : y*(y-1)=0 := by rw [mul_sub,←sq,fix,mul_one,sub_self]
  have z : x^2+x = y+t := by simp [y,add_assoc,CharTwo.add_self_eq_zero]
  refine ⟨x,?_⟩
  rcases mul_eq_zero.mp eq with a|a
  · exact Or.inl (z.trans (by rw [a,zero_add]))
  · exact Or.inr (z.trans (by rw [sub_eq_zero.mp a,add_comm]))

end
end Astra.Preparata
