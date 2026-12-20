module

public import Astra.CouponLift
public import Astra.PrepPrices

/-!
# Changing the alphabet more than once

A palette records a field-valued open-neighborhood coloring. It may
be multiplied by a binary coloring before being projected onto a new
alphabet. A final scale factor is reserved for the two-flip lift.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Astra.Preparata
open scoped Classical LinearAlgebra.Projectivization
noncomputable section

variable {b n m u q s j a v w t d : ℕ} {K A : Type}

theorem Coupon.closedLast (h : Coupon (n+1) A) : ClosedColors n A := by
  obtain ⟨f,seen⟩ := h
  let g := fun x : Word n => extendBit (parity x) x
  refine ⟨fun x => f (g x),?_⟩
  intro x a
  obtain ⟨i,hi⟩ := seen (extendBit (parity x+1) x) a
  cases i using Fin.cases with
  | zero =>
    left
    refine (congrArg f ?_).trans hi
    funext l
    cases l using Fin.cases with
    | zero =>
      simp [g,toggleOn,add_assoc,show (1:ZMod 2)+1=0 by decide]
    | succ k =>
      rw [toggleOff _ (Fin.succ_ne_zero k).symm]
      simp [g,extendBit]
  | succ k =>
    right
    refine ⟨k,(congrArg f ?_).trans hi⟩
    funext l
    cases l using Fin.cases with
    | zero =>
      rw [toggleOff _ (Fin.succ_ne_zero k)]
      simp [g,parityToggle]
    | succ l =>
      simp [g,extendBit,toggle,unitColumn]

theorem Coupon.closed (h : Coupon n A) (pos : 0 < n) : ClosedColors (n-1) A := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  exact h.closedLast

def Palette (w t : ℕ) : Prop :=
  ∃ (F : Type) (_ : Field F) (_ : Fintype F), Fintype.card F = t ∧ Coupon w F

theorem dyadicPalette (u : ℕ) (up : 0 < u) : Palette (2^u) (2^u) := by
  let K := GaloisField 2 u
  let _ : Fintype K := Fintype.ofFinite K
  have ord : Fintype.card K = 2^u := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 _ up.ne'
  exact ⟨K,inferInstance,inferInstance,ord,binaryCoupon ord⟩

def spreadWidth (b q s : ℕ) := (b-1)*((q^s-1)/(q-1))+1

theorem ClosedColors.newField [Fintype A] (h : ClosedColors (b-1) A)
    (prime : q.Prime) (sp : 0 < s) (small : q ≤ Fintype.card A) :
    Palette (spreadWidth b q s) (q^s) := by
  let _ : Fact q.Prime := ⟨prime⟩
  let F := GaloisField q s
  let _ : Fintype F := Fintype.ofFinite F
  have ord : Fintype.card F = q^s := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card q s sp.ne'
  have small' : Fintype.card (ZMod q) ≤ Fintype.card A := by rw [ZMod.card];exact small
  have size : Nat.card (ℙ (ZMod q) F) = (q^s-1)/(q-1) := by
    have base := Projectivization.card (ZMod q) F
    simp only [Nat.card_eq_fintype_card,ord,ZMod.card] at base
    have qbig := prime.two_le
    rw [base,Nat.mul_div_cancel _ (by omega)]
  exact ⟨F,inferInstance,inferInstance,ord,
    ((h.shrink small').project (A:=F) (n:=(b-1)*((q^s-1)/(q-1))) (by rw [size])).openOne⟩

theorem Palette.extend (h : Palette w t) (wp : 0 < w) (prime : q.Prime) (sp : 0 < s)
    (small : q ≤ t*2^v) :
    Palette (spreadWidth (w*2^v) q s) (q^s) := by
  obtain ⟨F,field,fin,order,seen⟩ := h
  have h2 := binaryCoupon (wordCard v)
  have size : Fintype.card (F × Word v) = t*2^v := by rw [Fintype.card_prod,order,wordCard]
  exact ((seen.product h2).closed (by positivity)).newField prime sp (by rw [size];exact small)

theorem Palette.scale (h : Palette w t) (vp : 0 < v) (small : prepLength j ≤ t)
    (enough : prepLength j ≤ 2^v) (fit : prepLength j*(w*2^v) ≤ n) :
    ∃ D : Finset (Word n), Exact 2 D ∧ D.card*(prepBase j*(t*2^v))^2 ≤ 2*2^n := by
  obtain ⟨F,field,fin,order,seen⟩ := h
  obtain ⟨L,field',fin',order',seen'⟩ := dyadicPalette v vp
  obtain ⟨C,cov,price⟩ := prepCover (j:=j) le_rfl
  obtain ⟨D,c,p⟩ := cov.doubleLift seen seen' (by rw [order];exact small)
    (by rw [order'];exact enough) fit
  rw [order,order'] at p
  refine ⟨D,c,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^prepLength j by positivity)
  linarith only [Nat.mul_le_mul_right ((prepBase j)^2) p,Nat.mul_le_mul_left (2^n) price]

def TenPercent (n : ℕ) : Prop := exactDensity 2 n ≤ 11/10 ∧ ballDensity 2 n ≤ 11/10

theorem atMostTen {B : ℕ} (pos : 0 < B) (np : 1 ≤ n) (bd : 10*(n+1)^2 ≤ 11*B^2)
    (proof : ∃ D : Finset (Word n), Exact 2 D ∧ D.card*B^2 ≤ 2*2^n) :
    TenPercent n := by
  obtain ⟨D,cov,h⟩ := proof
  obtain ⟨x,y⟩ := densityPairCost (by positivity) cov h
  have half : ∀ r : ℕ, 2*r ≤ (n+1)^2 → (2:ℝ)*r/(↑(B^2 : ℕ)) ≤ 11/10 := by
    intro r hr
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast (show 2*r*10 ≤ 11*B^2 by linarith only [bd,hr])
  have vol : 2*volume n 2 ≤ (n+1)^2 := by rw [ballDouble];linarith only [np]
  exact ⟨x.trans (half _ ((Nat.mul_le_mul_left _ (sphere_le_ball _ _)).trans vol)),y.trans (half _ vol)⟩

def TenPiece (a b : ℕ) : Prop := ∀ n k : ℕ, a*2^k ≤ n → n < b*2^k → TenPercent n

theorem Palette.interval (h : Palette w t) (vp : 0 < v) (small : prepLength j ≤ t)
    (enough : prepLength j ≤ 2^v) (ap : 0 < a) (fit : prepLength j*(w*2^v) ≤ a)
    (price : 10*b^2 ≤ 11*(prepBase j*(t*2^v))^2) : TenPiece a b := by
  intro n k lo hi
  have vp' : 0 < v+k := by omega
  have one : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have np := (Nat.le_mul_of_pos_right _ one).trans lo
  have en : prepLength j ≤ 2^(v+k) := by
    rw [pow_add]
    exact enough.trans (Nat.le_mul_of_pos_right _ one)
  have fit' : prepLength j*(w*2^(v+k)) ≤ n := by
    rw [pow_add,←mul_assoc w,←mul_assoc]
    exact (Nat.mul_le_mul_right _ fit).trans lo
  have len : 0 < prepLength j := by unfold prepLength prepBase;positivity
  have p := len.trans_le small
  have bp : 0 < prepBase j*(t*2^(v+k)) := by unfold prepBase;positivity
  refine atMostTen bp (by omega) ?_ (h.scale vp' small en fit')
  calc
    _ ≤ 10*(b*2^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 10*b^2*(2^k)^2 := by rw [mul_pow,mul_assoc]
    _ ≤ 11*(prepBase j*(t*2^v))^2*(2^k)^2 := Nat.mul_le_mul_right _ price
    _ = _ := by rw [pow_add];ring

theorem TenPiece.link (x : TenPiece a b) (y : TenPiece b d) : TenPiece a d := by
  intro n k lo hi
  rcases lt_or_ge n (b*2^k) with mid|mid
  · exact x n k lo mid
  · exact y n k mid hi

theorem TenPiece.all (x : TenPiece (2^a) (2^(a+1))) (lo : 2^a ≤ n) : TenPercent n := by
  have np : 0 < n := (show 0 < 2^a by positivity).trans_le lo
  have e : a ≤ Nat.log 2 n := (Nat.le_log_iff_pow_le (by decide) np.ne').mpr lo
  let k := Nat.log 2 n - a
  have h : a+k=Nat.log 2 n := Nat.add_sub_of_le e
  apply x n k
  · rw [←pow_add,h];exact Nat.pow_log_le_self _ np.ne'
  · rw [←pow_add,show a+1+k = Nat.log 2 n+1 by omega]
    exact Nat.lt_pow_succ_log_self (by decide) _

end
end Astra.Hamming
