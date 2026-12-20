module

public import Astra.Nested

/-!
# Relabeling the colors after the final scaling step

The two fields used for the last two checks can be chosen independently
of all the fields used for constructing the coloring. This allows a
small power-of-two scaling factor, even one, before the final relabeling.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {b n m u q s z p h t v w j a B : ℕ} {P A : Type}

theorem Coupon.map [Fintype P] [Fintype A] [Nonempty A] (c : Coupon n P)
    (le : Fintype.card A ≤ Fintype.card P) : Coupon n A := by
  obtain ⟨f,seen⟩ := c
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le le
  let g := Function.invFun e
  have inv : Function.LeftInverse g e := Function.leftInverse_invFun e.injective
  refine ⟨g ∘ f,?_⟩
  intro x a
  obtain ⟨i,h⟩ := seen x (e a)
  exact ⟨i,(congrArg g h).trans (inv a)⟩

theorem Exact.relabel [Field P] [Field A] [Fintype P] [Fintype A]
    {C : Finset (Word m)} (h : Exact 2 C)
    (colors : Coupon w (P × A)) (pEnough : m ≤ Fintype.card P) (aEnough : m ≤ Fintype.card A)
    (fit : m*w ≤ n) :
    ∃ D : Finset (Word n), Exact 2 D ∧
      D.card*(2^m*(Fintype.card P*Fintype.card A)^2) ≤ 2^n*C.card := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin m) (β:=P) (by simpa using pEnough)
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin m) (β:=A) (by simpa using aEnough)
  obtain ⟨D,c,g⟩ := h.couponLift colors (bothSpan e f) fit
  refine ⟨D,c,?_⟩
  simp only [Fintype.card_prod] at g
  rw [mul_pow,sq,sq]
  exact g

theorem Palette.reprice (base : ClassCover B m) (src : Palette w t)
    (prime : Nat.Prime p) (sp : 0 < s) (up : 0 < u)
    (l1 : m ≤ p^s) (l2 : m ≤ 2^u) (size : p^s*2^u ≤ t*2^v) (fit : m*(w*2^v) ≤ n) :
    ∃ D : Finset (Word n), Exact 2 D ∧ D.card*(B*(p^s*2^u))^2 ≤ 2*2^n := by
  obtain ⟨_,_,C,_,_,_,cov,price⟩ := base
  obtain ⟨K,field,fin,ct,c⟩ := src
  let _ : Fact p.Prime := ⟨prime⟩
  let P := GaloisField p s
  let _ : Fintype P := Fintype.ofFinite P
  have cp : Fintype.card P = p^s := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card p _ sp.ne'
  obtain ⟨L,_,_,cl,_⟩ := dyadicPalette u up
  have a := c.product (binaryCoupon (wordCard v))
  have b := a.map (A:=P × L) (by rw [Fintype.card_prod,Fintype.card_prod,cp,cl,ct,wordCard];exact size)
  obtain ⟨D,e,g⟩ := cov.relabel b (by rw [cp];exact l1) (by rw [cl];exact l2) fit
  rw [cp,cl] at g
  refine ⟨D,e,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^m by positivity)
  linarith only [Nat.mul_le_mul_right (B^2) g,Nat.mul_le_mul_left (2^n) price]

theorem Palette.cheaper (base : ClassCover B m) (src : Palette w t)
    (prime : Nat.Prime p) (sp : 0 < s) (up : 0 < u)
    (l1 : m ≤ p^s) (l2 : m ≤ 2^u) (size : p^s*2^u ≤ t*2^v)
    (ap : 0 < a) (bp : 0 < B) (fit : m*(w*2^v) ≤ a)
    (price : 10*b^2 ≤ 11*(B*(p^s*2^u))^2) : TenPiece a b := by
  intro n k lo hi
  have e : 0 < p := prime.pos
  have large : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have np := (Nat.le_mul_of_pos_right _ large).trans lo
  have l : m ≤ 2^(u+k) := l2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have sz : p^s*2^(u+k) ≤ t*2^(v+k) := by
    rw [pow_add,pow_add,←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right _ size
  have f : m*(w*2^(v+k)) ≤ n := by
    rw [pow_add,←mul_assoc w,←mul_assoc]
    exact (Nat.mul_le_mul_right _ fit).trans lo
  refine atMostTen (by positivity) (by omega) ?_
    (src.reprice base prime sp (by omega) l1 l sz f)
  calc
    _ ≤ 10*(b*2^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 10*b^2*(2^k)^2 := by rw [mul_pow,mul_assoc]
    _ ≤ 11*(B*(p^s*2^u))^2*(2^k)^2 := Nat.mul_le_mul_right _ price
    _ = _ := by rw [pow_add];ring

theorem TenPiece.cover {a : ℕ} (p : 0 < a) (piece : TenPiece a (2*a)) (h : a ≤ n) :
    TenPercent n := by
  have pos : 0 < n/a := Nat.div_pos h p
  let k := Nat.log 2 (n/a)
  obtain ⟨lo,hi⟩ := dyadic (n/a) pos
  apply piece n k
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le p).mp lo
  · rw [mul_right_comm]
    exact (Nat.div_lt_iff_lt_mul p).mp hi

end
end Astra.Hamming
