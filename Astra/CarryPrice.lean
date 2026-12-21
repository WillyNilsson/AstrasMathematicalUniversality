module

public import Astra.Partition

/-!
# Finite intervals for a partially expanded alphabet

There are two types of witnesses. One uses a single field for a single
interval. The other has a second field of binary order and works on
every dyadic dilation of the interval.
-/
@[expose] public section

namespace Astra.Hamming
open Finset
open scoped Classical
noncomputable section

variable {b n m u q s z p h t v w j a B g r : ℕ}

def Slopes (m r : ℕ) : Prop :=
  ∃ (A G : Type) (_ : AddCommGroup A) (_ : AddCommGroup G)
    (_ : Fintype A) (_ : Fintype G), Fintype.card A = r ∧ Fintype.card G = r^2 ∧
    ∃ f : Fin m → A →+ G, SpanPairs f

theorem Slopes.prod (left : Slopes m p) (right : Slopes m q) : Slopes m (p*q) := by
  obtain ⟨A,G,_,_,_,_,a,b,f,l⟩ := left
  obtain ⟨P,Q,_,_,_,_,c,d,g,t⟩ := right
  exact ⟨A × P,G × Q,inferInstance,inferInstance,inferInstance,inferInstance,
    by rw [Fintype.card_prod,a,c],by rw [Fintype.card_prod,b,d,mul_pow],_,prodSpan l t⟩

theorem powerSlopes (prime : Nat.Prime p) (sp : 0 < s) (enough : m ≤ p^s) :
    Slopes m (p^s) := by
  obtain ⟨_,⟨_,A,G,_,_,_,_,_,_,_,cp,cg,_,f,span⟩,_⟩ :=
    fieldLines prime sp enough prime.pos
  exact ⟨A,G,inferInstance,inferInstance,inferInstance,inferInstance,cp,cg,f,span⟩

theorem Supply.buy (src : Supply w t) (base : PartitionSize m B)
    (checks : Slopes m r) (size : r ≤ t) (fit : m*w ≤ n) : PartitionSize n (B*r) := by
  obtain ⟨F,_,ct,c⟩ := src
  obtain ⟨A,G,_,_,_,_,ca,cg,f,span⟩ := checks
  have colors := c.map (A:=A) (by rw [ct,ca];exact size)
  exact base.lift colors span fit cg

def TenPartition (n : ℕ) : Prop :=
  ∃ (Y : Type) (_ : Fintype Y), TwoColors n Y ∧ 10*volume n 2 ≤ 11*Fintype.card Y

theorem TenPartition.prices (pc : TenPartition n) : TenPercent n := by
  obtain ⟨Y,_,col,bd⟩ := pc
  obtain ⟨D,cov,h⟩ := col.small
  have pos : 0 < Fintype.card Y := by
    obtain ⟨f,_⟩ := col
    exact Fintype.card_pos_iff.mpr ⟨f 0⟩
  have code : D.card*(2*Fintype.card Y) ≤ 2*2^n := by linarith only [h]
  obtain ⟨x,y⟩ := densityPairCost (by positivity) cov code
  have price (k : ℕ) (hk : k ≤ volume n 2) :
      (2:ℝ)*k/↑(2*Fintype.card Y:ℕ) ≤ 11/10 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    exact_mod_cast (show 2*k*10 ≤ 11*(2*Fintype.card Y) by linarith only [bd,hk])
  exact ⟨x.trans (price _ (sphere_le_ball _ _)),y.trans (price _ le_rfl)⟩

theorem atMostTenColors (_pos : 0 < B) (np : 1 ≤ n) (bd : 10*(n+1)^2 ≤ 11*B^2)
    (proof : PartitionSize n B) : TenPartition n := by
  obtain ⟨Y,_,col,eq⟩ := proof
  exact ⟨Y,inferInstance,col,by linarith only [bd,ballDouble n,np,eq]⟩

def TenDilation (a b : ℕ) := ∀ n k : ℕ, a*2^k ≤ n → n < b*2^k → TenPartition n

theorem TenDilation.link (x : TenDilation a b) (y : TenDilation b u) : TenDilation a u := by
  intro n k lo hi
  rcases lt_or_ge n (b*2^k) with mid|mid
  · exact x n k lo mid
  · exact y n k mid hi

theorem TenDilation.cover (p : 0 < a) (piece : TenDilation a (2*a)) (h : a ≤ n) :
    TenPartition n := by
  have pos : 0 < n/a := Nat.div_pos h p
  let k := Nat.log 2 (n/a)
  obtain ⟨lo,hi⟩ := dyadic (n/a) pos
  apply piece n k
  · rw [mul_comm]
    exact (Nat.le_div_iff_mul_le p).mp lo
  · rw [mul_right_comm]
    exact (Nat.div_lt_iff_lt_mul p).mp hi

def TenRange (a b : ℕ) : Prop := ∀ n : ℕ, a ≤ n → n < b → TenPartition n

theorem TenRange.link (x : TenRange a b) (y : TenRange b u) : TenRange a u := by
  intro n lo hi
  rcases lt_or_ge n b with e|e
  · exact x n lo e
  · exact y n e hi

theorem TenRange.finish (x : TenRange a b) (y : TenDilation b (2*b))
    (p : 0 < b) (lo : a ≤ n) : TenPartition n := by
  rcases lt_or_ge n b with e|e
  · exact x n lo e
  · exact y.cover p e

theorem Supply.direct (src : Supply w t) (base : PartitionSize m B)
    (prime : Nat.Prime p) (sp : 0 < s) (enough : m ≤ p^s)
    (size : p^s ≤ t*2^v) (ap : 0 < a) (bp : 0 < B) (fit : m*(w*2^v) ≤ a)
    (price : 10*b^2 ≤ 11*(B*p^s)^2) : TenRange a b := by
  intro n lo hi
  have pos := prime.pos
  refine atMostTenColors (by positivity) (ap.trans_le lo) ?_
    ((src.scale v).buy base (powerSlopes prime sp enough) size (fit.trans lo))
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show n+1 ≤ b by omega) _)).trans price

theorem Supply.dilate (src : Supply w t) (base : PartitionSize m B)
    (prime : Nat.Prime p) (sp : 0 < s) (up : 0 < u)
    (l1 : m ≤ p^s) (l2 : m ≤ 2^u) (size : p^s*2^u ≤ t*2^v)
    (ap : 0 < a) (bp : 0 < B) (fit : m*(w*2^v) ≤ a)
    (price : 10*b^2 ≤ 11*(B*(p^s*2^u))^2) : TenDilation a b := by
  intro n k lo hi
  have e := prime.pos
  have large : 1 ≤ 2^k := Nat.one_le_pow _ _ (by decide)
  have np := (Nat.le_mul_of_pos_right _ large).trans lo
  have l : m ≤ 2^(u+k) := l2.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have sz : p^s*2^(u+k) ≤ t*2^(v+k) := by
    rw [pow_add,pow_add,←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right _ size
  have f : m*(w*2^(v+k)) ≤ n := by
    rw [pow_add,←mul_assoc w,←mul_assoc]
    exact (Nat.mul_le_mul_right _ fit).trans lo
  have checks := (powerSlopes prime sp l1).prod (powerSlopes Nat.prime_two (by omega) l)
  refine atMostTenColors (by positivity) (by omega) ?_
    ((src.scale (v+k)).buy base checks sz f)
  calc
    _ ≤ 10*(b*2^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 10*b^2*(2^k)^2 := by rw [mul_pow,mul_assoc]
    _ ≤ 11*(B*(p^s*2^u))^2*(2^k)^2 := Nat.mul_le_mul_right _ price
    _ = _ := by rw [pow_add];ring

end
end Astra.Hamming
