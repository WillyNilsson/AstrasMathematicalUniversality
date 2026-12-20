module

public import Astra.Gray
public import Astra.Puncture
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Seeing all colors in a binary neighborhood

A binary Hamming coloring, a surjection of colors and a projective
Hamming coloring implement the alphabet change. Adding an ignored
coordinate converts a closed-neighborhood coloring to an open one.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Astra.Preparata
open scoped Classical LinearAlgebra.Projectivization
noncomputable section

variable {b n m u q s : ℕ} {K A I : Type}

def SeesAll (f : Word n → A) : Prop := ∀ x a, ∃ i, f (toggle x i) = a

def ClosedColors (n : ℕ) (A : Type) : Prop :=
  ∃ f : Word n → A, ∀ x a, f x = a ∨ ∃ i, f (toggle x i) = a

def Coupon (n : ℕ) (A : Type) : Prop := ∃ f : Word n → A, SeesAll f

def readBlock (f : I × Fin b ↪ Fin n) (x : Word n) (i : I) : Word b :=
  fun k => x (f (i,k))

theorem readAt (f : I × Fin b ↪ Fin n) (x : Word n) (i : I) (k : Fin b) :
    readBlock f (toggle x (f (i,k))) i = toggle (readBlock f x i) k := by
  funext t
  simp [readBlock,toggle,unitColumn,f.injective.eq_iff]

theorem readOff (f : I × Fin b ↪ Fin n) (x : Word n) {i j : I} (ne : j ≠ i) (k : Fin b) :
    readBlock f (toggle x (f (i,k))) j = readBlock f x j := by
  funext t
  exact toggleOff x (f.injective.ne (by simp [Ne.symm ne]))

theorem changeSum {G : Type} [AddCommGroup G] [Fintype I] (f : I × Fin b ↪ Fin n)
    (x : Word n) (i : I) (k : Fin b) (h : I → Word b → G) (z : G)
    (gain : h i (toggle (readBlock f x i) k) = h i (readBlock f x i)+z) :
    ∑ j, h j (readBlock f (toggle x (f (i,k))) j) =
      (∑ j, h j (readBlock f x j)) + z := by
  apply bumpSum i
  · intro j ne
    rw [readOff f x ne]
  · rw [readAt]
    exact gain

theorem ClosedColors.openOne (h : ClosedColors n A) : Coupon (n+1) A := by
  obtain ⟨f,seen⟩ := h
  refine ⟨fun x => f (puncture x),?_⟩
  intro x a
  rcases seen (puncture x) a with stay|⟨i,p⟩
  · refine ⟨0,?_⟩
    have eq : puncture (toggle x 0) = puncture x := by
      funext t
      exact toggleOff x (Fin.succ_ne_zero t).symm
    exact (congrArg f eq).trans stay
  · refine ⟨i.succ,?_⟩
    have eq : puncture (toggle x i.succ) = toggle (puncture x) i := by
      funext t
      simp [puncture,toggle,unitColumn]
    exact (congrArg f eq).trans p

theorem ClosedColors.shrink [Fintype K] [Fintype A] [Nonempty A] (h : ClosedColors n K)
    (size : Fintype.card A ≤ Fintype.card K) : ClosedColors n A := by
  obtain ⟨f,seen⟩ := h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  let g := Function.invFun e
  have inv : Function.LeftInverse g e := Function.leftInverse_invFun e.injective
  refine ⟨fun x => g (f x),?_⟩
  intro x a
  rcases seen x (e a) with p|⟨i,p⟩
  · exact Or.inl ((congrArg g p).trans (inv a))
  · exact Or.inr ⟨i,(congrArg g p).trans (inv a)⟩

theorem linearColors {G : Type} [AddCommGroup G] [Module (ZMod 2) G]
    (c : Fin n → G) (x : Word n) (i : Fin n) :
    syndrome c (toggle x i) = syndrome c x + c i := by
  rw [toggle,map_add,syndrome_apply c (unitColumn i)]
  simp [unitColumn,ite_smul]

theorem binaryClosed (u : ℕ) : ClosedColors (2^u-1) (Word u) := by
  let n := 2^u-1
  let e : Fin n ≃ {v : Word u // v ≠ 0} := Fintype.equivOfCardEq (by simp [n])
  let c := fun i => (e i).val
  refine ⟨syndrome c,?_⟩
  intro x a
  by_cases same : syndrome c x = a
  · exact Or.inl same
  obtain ⟨i,hi⟩ := e.surjective ⟨a-syndrome c x,sub_ne_zero.mpr (Ne.symm same)⟩
  have eq : c i = a-syndrome c x := congrArg Subtype.val hi
  exact Or.inr ⟨i,by rw [linearColors,eq,add_sub_cancel]⟩

theorem binaryCoupon [Fintype A] [Nonempty A] (size : Fintype.card A = 2^u) :
    Coupon (2^u) A := by
  have h := (binaryClosed u).shrink (A:=A) (by rw [wordCard,size])
  simpa only [Nat.sub_add_cancel (Nat.one_le_pow u 2 (by decide))] using h.openOne

theorem ClosedColors.project [Field K] [Fintype K] [AddCommGroup A] [Module K A]
    [Fintype A] (h : ClosedColors b K) (fit : b*Nat.card (ℙ K A) ≤ n) :
    ClosedColors n A := by
  let _ : Fintype (ℙ K A) := Fintype.ofFinite _
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=(ℙ K A) × Fin b) (β:=Fin n)
    (by simpa [Nat.card_eq_fintype_card,mul_comm] using fit)
  obtain ⟨color,seen⟩ := h
  let score := fun (i : ℙ K A) (w : Word b) => color w • i.rep
  let out := fun x => ∑ i, score i (readBlock f x i)
  refine ⟨out,?_⟩
  intro x a
  by_cases eq : out x = a
  · exact Or.inl eq
  have ne := sub_ne_zero.mpr (Ne.symm eq)
  let i := Projectivization.mk K (a-out x) ne
  obtain ⟨c,hc⟩ := (Projectivization.mk_eq_mk_iff' K _ i.rep ne i.rep_ne_zero).mp
    (Projectivization.mk_rep i).symm
  rcases seen (readBlock f x i) (color (readBlock f x i)+c) with stay|⟨k,gain⟩
  · have zero : c=0 := add_left_cancel ((add_zero _).trans stay) |>.symm
    rw [zero,zero_smul] at hc
    exact (ne hc.symm).elim
  · refine Or.inr ⟨f (i,k),?_⟩
    have up : score i (toggle (readBlock f x i) k) = score i (readBlock f x i)+(a-out x) :=
      by simp only [score,gain,add_smul,hc]
    exact (changeSum f x i k score _ up).trans (add_sub_cancel _ _)

def projectiveWidth (u q s : ℕ) := (2^u-1)*((q^s-1)/(q-1))+1

theorem projectiveCoupon [Fact q.Prime] (s : ℕ) (sp : 0 < s) (small : q ≤ 2^u) :
    Coupon (projectiveWidth u q s) (GaloisField q s) := by
  let F := GaloisField q s
  let _ : Fintype F := Fintype.ofFinite F
  have h := (binaryClosed u).shrink (A:=ZMod q) (by rw [wordCard,ZMod.card];exact small)
  have size : Nat.card (ℙ (ZMod q) F) = (q^s-1)/(q-1) := by
    have base := Projectivization.card (ZMod q) F
    rw [GaloisField.card q s sp.ne',Nat.card_eq_fintype_card (α:=ZMod q),ZMod.card] at base
    have qbig := (Fact.out : q.Prime).two_le
    rw [base,Nat.mul_div_cancel _ (by omega)]
  exact (h.project (A:=F) (n:=(2^u-1)*((q^s-1)/(q-1))) (by rw [size])).openOne

end
end Astra.Hamming
