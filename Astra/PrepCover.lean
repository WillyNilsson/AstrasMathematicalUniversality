module

public import Astra.Gray

/-!
# An exact two-flip cover from quaternary checks and binary repair

The odd-degree quaternary construction uses two bits per field element.
The remaining check values are covered by two ordinary binary blocks,
one for each summand in a direct decomposition of the additive field.
-/
@[expose] public section

namespace Astra.Preparata
open Finset Astra.Hamming
open scoped Classical
noncomputable section

variable {K J : Type} [Field K] [CharP K 2] [Fintype K] [Fintype J] {n j : ℕ}

theorem distinctSteps (x : Word n) {i l : Fin n} (ne : i ≠ l) :
    hammingDist x (toggle (toggle x i) l) = 2 := by
  have a := toggleDistance x x i
  have b := toggleDistance (toggle x i) x l
  simp at a
  simp [toggleOff x ne,a] at b
  rw [hammingDist_comm]
  exact b

theorem twoSteps {G : Type} [AddCommGroup G] (f : Word n → G) (x : Word n) (a b : G)
    (ne : a+b ≠ 0) (first : ∀ w, ∃ i, f (toggle w i) = f w+a)
    (second : ∀ w, ∃ i, f (toggle w i) = f w+b) :
    ∃ y, hammingDist x y = 2 ∧ f y = f x+(a+b) := by
  obtain ⟨i,p⟩ := first x
  obtain ⟨l,q⟩ := second (toggle x i)
  rw [p,add_assoc] at q
  have diff : i ≠ l := by
    rintro rfl
    have eq : toggle (toggle x i) i = x := by
      funext t
      simp only [toggle,Pi.add_apply,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    rw [eq] at q
    exact ne (add_left_cancel (q.symm.trans (add_zero _).symm))
  exact ⟨_,distinctSteps x diff,q⟩

def Supplement (e : J → K) : Prop := ∀ y, ∃ i l, i ≠ l ∧ e i + e l = y

theorem realize (f : Layout K J n) (e : J → K) (full : Supplement e)
    (x : Word n) {z : Check K} (h : Move z) :
    ∃ y, hammingDist x y = 2 ∧ checksum f e y = checksum f e x + z := by
  rcases h with ⟨u,rfl⟩ | ⟨a,b,ne,rfl⟩ | ⟨a,b,d⟩
  · obtain ⟨i,l,ne,eq⟩ := full u
    have diff : f (.inr i) ≠ f (.inr l) := f.injective.ne (by simp [ne])
    refine ⟨_,distinctSteps x diff,?_⟩
    rw [extraFlip,extraFlip,add_assoc]
    congr 1
    apply Prod.ext
    · exact zero_add _
    apply Digit.ext
    · exact zero_add _
    · change e i+e l+0*0=u
      simp [eq]
  · rw [sub_eq_add_neg]
    apply twoSteps _ _ _ _ _ (fun w => (available f e w a).1) (fun w => (available f e w b).2)
    intro bad
    have same := sub_eq_zero.mp (show column a-column b=0 by rw [sub_eq_add_neg,bad])
    exact ne (congrArg (fun t : Check K => t.2.low) same)
  · have nz : column a + column b ≠ 0 := by
      intro h
      have u : (1:ZMod 4)+1=0 := congrArg Prod.fst h
      contradiction
    rcases d with d|d
    · rw [d]
      exact twoSteps _ _ _ _ nz (fun w => (available f e w a).1) (fun w => (available f e w b).1)
    · rw [d,neg_add_rev]
      exact twoSteps _ _ _ _ (by rw [←neg_add_rev];exact neg_ne_zero.mpr nz)
        (fun w => (available f e w b).2) (fun w => (available f e w a).2)

theorem prepWithExtras (ord : Fintype.card K = 2^(2*j+1)) (e : J → K) (full : Supplement e)
    (fit : 2*Fintype.card K+Fintype.card J ≤ n) :
    ∃ C : Finset (Word n), Exact 2 C ∧ C.card*(2*(Fintype.card K)^2) ≤ 2^n := by
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=(K × Bool) ⊕ J) (β:=Fin n)
    (by simpa [mul_comm] using fit)
  obtain ⟨w,price⟩ := cheapShift (fun x => -checksum f e x) (targets K)
  rw [checkCard,wordCard] at price
  have small : (targets K).card ≤ 2 := (card_insert_le _ _).trans_eq (by simp)
  refine ⟨univ.filter (fun x => -checksum f e x - w ∈ targets K),?_,?_⟩
  · intro x
    obtain ⟨t,ht,step⟩ := locate ord (-checksum f e x - w)
    obtain ⟨y,d,val⟩ := realize f e full x step
    refine ⟨y,mem_filter.mpr ⟨mem_univ _,?_⟩,d⟩
    rw [val,show -(checksum f e x + (-checksum f e x - w - t)) - w = t by abel]
    exact ht
  · have b := price.trans (Nat.mul_le_mul_left _ small)
    have split (p q r : ℕ) (h : p*(4*q^2) ≤ r*2) : p*(2*q^2) ≤ r := by linarith only [h]
    convert split _ _ _ b using 3
    ext x; simp

omit [CharP K 2] in
theorem supplementExists (ord : Fintype.card K = 2^(2*j+1)) [Algebra (ZMod 2) K] :
    ∃ e : (Word j ⊕ Word (j+1)) → K, Supplement e := by
  let V := Word j × Word (j+1)
  have size : Fintype.card V = Fintype.card K := by
    rw [Fintype.card_prod,wordCard,wordCard,←pow_add,ord,show j+(j+1)=2*j+1 by omega]
  have dims : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) K := by
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    rw [Module.card_eq_pow_finrank (K:=ZMod 2) (V:=V),
      Module.card_eq_pow_finrank (K:=ZMod 2) (V:=K),ZMod.card] at size
    exact size
  let g := LinearEquiv.ofFinrankEq V K dims
  let e := Sum.elim (fun x => g (x,0)) (fun y => g (0,y))
  refine ⟨e,?_⟩
  intro t
  obtain ⟨⟨x,y⟩,h⟩ := g.surjective t
  have pair : ((x,0) : V)+(0,y)=(x,y) := by ext <;> simp
  refine ⟨.inl x,.inr y,by simp,?_⟩
  change g (x,0) + g (0,y) = t
  rw [←map_add,pair,h]

end
end Astra.Preparata

namespace Astra.Hamming
open Finset Astra.Preparata
open scoped Classical
noncomputable section

def prepBase (j : ℕ) := 2^(2*j+2)
def prepLength (j : ℕ) := prepBase j + 3*2^j

theorem prepCover {n j : ℕ} (fit : prepLength j ≤ n) :
    ∃ C : Finset (Word n), Exact 2 C ∧ C.card*(prepBase j)^2 ≤ 2*2^n := by
  let K := GaloisField 2 (2*j+1)
  let _ : Fintype K := Fintype.ofFinite K
  have ord : Fintype.card K = 2^(2*j+1) := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ (by omega)
  obtain ⟨e,h⟩ := supplementExists ord
  have eq : prepBase j = 2 * Fintype.card K := by rw [prepBase,ord,pow_succ' 2 (2*j+1)]
  have len : 2*Fintype.card K + Fintype.card (Word j ⊕ Word (j+1)) ≤ n := by
    rw [Fintype.card_sum,wordCard,wordCard,pow_succ,←eq]
    unfold prepLength at fit
    omega
  obtain ⟨C,cov,p⟩ := prepWithExtras ord e h len
  exact ⟨C,cov,by rw [eq];linarith only [p]⟩

end
end Astra.Hamming
