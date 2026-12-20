module

public import Astra.LineLift
public import Astra.Reprice

/-!
# Projecting only part of a color

An input color becomes a pair in P × U. Each direction acts on P
and copies U by the identity. The output alphabet has size |P|^s |U|,
even when the auxiliary alphabet U has no field structure.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical LinearAlgebra.Projectivization
noncomputable section

variable {b n m u q s z p h t v w j a B g r : ℕ} {P A K : Type}

def Supply (w t : ℕ) : Prop :=
  ∃ (F : Type) (_ : Fintype F), Fintype.card F = t ∧ Coupon w F

theorem binarySupply (b : ℕ) : Supply (2^b) (2^b) :=
  ⟨Word b,inferInstance,wordCard b,binaryCoupon (wordCard b)⟩

theorem Palette.supply (h : Palette w t) : Supply w t := by
  obtain ⟨F,_,_,ord,c⟩ := h
  exact ⟨F,inferInstance,ord,c⟩

theorem Supply.scale (src : Supply w t) (v : ℕ) : Supply (w*2^v) (t*2^v) := by
  obtain ⟨F,_,ord,c⟩ := src
  exact ⟨F × Word v,inferInstance,by rw [Fintype.card_prod,ord,wordCard],
    c.product (binaryCoupon (wordCard v))⟩

theorem Supply.carry [AddCommGroup P] [AddCommGroup A] [Fintype P] [Fintype A]
    (src : Supply w t) (wp : 0 < w) (gp : 0 < g) (small : Fintype.card P*g ≤ t)
    {d : Fin h → P →+ A} (span : ∀ a, ∃ i x, d i x = a) :
    Supply ((w-1)*h+1) (Fintype.card A*g) := by
  obtain ⟨F,_,ord,c⟩ := src
  let _ : NeZero g := ⟨gp.ne'⟩
  let e := fun i => (d i).prodMap (AddMonoidHom.id (ZMod g))
  have all : ∀ a, ∃ i x, e i x = a := by
    rintro ⟨a,y⟩
    obtain ⟨i,x,hx⟩ := span a
    exact ⟨i,(x,y),Prod.ext hx rfl⟩
  have col := (c.closed wp).shrink (A:=P × ZMod g) (by
    rw [Fintype.card_prod,ZMod.card,ord];exact small)
  exact ⟨A × ZMod g,inferInstance,by rw [Fintype.card_prod,ZMod.card],(col.lines all).openOne⟩

theorem Supply.byLines (src : Supply w t) (wp : 0 < w) (gp : 0 < g) (small : q*g ≤ t)
    (line : Lines m q s h) :
    Supply ((w-1)*h+1) (q^s*g) := by
  obtain ⟨P,A,G,_,_,_,_,_,_,cp,ca,_,⟨d,span⟩,_⟩ := line
  rw [←ca]
  exact src.carry wp gp (by rw [cp];exact small) span

theorem Supply.byField [Field K] [Fintype K] (src : Supply w t) (wp : 0 < w)
    (gp : 0 < g) (small : q*g ≤ t) (ord : Fintype.card K = q) (sp : 0 < s) :
    Supply (spreadWidth w q s) (q^s*g) := by
  let F := Fin s → K
  let L := ℙ K F
  let _ : Fintype L := Fintype.ofFinite L
  let h := Fintype.card L
  let E : Fin h ≃ L := Fintype.equivOfCardEq (Fintype.card_fin _)
  have size : Fintype.card F = q^s := by simp [F,ord]
  have count : q^s - 1 = h*(q-1) := by
    simpa only [Nat.card_eq_fintype_card,size,ord] using Projectivization.card K F
  have big : 1 < q := ord ▸ Fintype.one_lt_card
  have width : (q^s-1)/(q-1) = h := by rw [count,Nat.mul_div_cancel _ (by omega)]
  let d := fun i => (LinearMap.toSpanSingleton K F (E i).rep).toAddMonoidHom
  have all : ∀ a, ∃ i x, d i x = a := by
    intro a
    by_cases same : a=0
    · let _ : Nonempty (Fin s) := ⟨⟨0,sp⟩⟩
      have ne := one_ne_zero (α:=F)
      exact ⟨E.symm (Projectivization.mk K 1 ne),0,by rw [map_zero,same]⟩
    let i := Projectivization.mk K a same
    obtain ⟨x,hx⟩ := (Projectivization.mk_eq_mk_iff' K _ i.rep same i.rep_ne_zero).mp
      (Projectivization.mk_rep i).symm
    refine ⟨E.symm i,x,?_⟩
    simp only [d,Equiv.apply_symm_apply]
    exact hx
  rw [spreadWidth,width,←size]
  exact src.carry wp gp (by rw [ord];exact small) all

theorem Supply.byPower (src : Supply w t) (wp : 0 < w) (gp : 0 < g)
    (prime : Nat.Prime p) (ap : 0 < a) (sp : 0 < s) (small : p^a*g ≤ t) :
    Supply (spreadWidth w (p^a) s) ((p^a)^s*g) := by
  let _ : Fact p.Prime := ⟨prime⟩
  let F := GaloisField p a
  let _ : Fintype F := Fintype.ofFinite F
  have ord : Fintype.card F = p^a := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card p _ ap.ne'
  exact src.byField wp gp small ord sp

theorem Supply.lift (src : Supply w t) (base : ClassCover B m)
    (line : Lines m r 1 h) (size : r ≤ t) (fit : m*w ≤ n) :
    ∃ D : Finset (Word n), Exact 2 D ∧ D.card*(B*r)^2 ≤ 2*2^n := by
  obtain ⟨_,_,C,_,_,_,cov,price⟩ := base
  obtain ⟨F,_,ct,c⟩ := src
  obtain ⟨P,A,G,_,_,_,_,_,_,_,ca,cg,_,f,span⟩ := line
  simp only [pow_one] at ca cg
  have colors := c.map (A:=A) (by rw [ct,ca];exact size)
  obtain ⟨D,e,g⟩ := cov.couponLift colors span fit
  rw [cg] at g
  refine ⟨D,e,?_⟩
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^m by positivity)
  linarith only [Nat.mul_le_mul_right (B^2) g,Nat.mul_le_mul_left (2^n) price]

end
end Astra.Hamming
