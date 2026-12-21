module

public import Astra.SplitRate
public import Astra.ManyColors

/-!
# An interface to short intervals containing primes

This file defines an explicit hypothesis, not a new axiom. An interval
of length X^(b/a) gives relative precision 1/z as soon as X^(a-b) ≥ z^a.
The unconditional estimate in SplitRate does not use this hypothesis.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Asymptotics
open scoped Classical
noncomputable section

def PrimeWindow (a b : ℕ) :=
  ∃ N : ℕ, ∀ X ≥ N, ∃ p, Nat.Prime p ∧ p ≤ X ∧ (X-p)^a ≤ X^b

namespace Short

variable {a b d X L B z q p j m M N n t g : ℕ}

def Wind (N a b : ℕ) := ∀ X ≥ N, ∃ p, Nat.Prime p ∧ p ≤ X ∧ (X-p)^a ≤ X^b

theorem near (gap : Wind N a b) (dp : 0 < d) (ab : a=b+d) (large : N ≤ X)
    (room : z^a ≤ X^d) (big : 2 ≤ z) :
    ∃ p, Nat.Prime p ∧ p ≤ X ∧ X ≤ 2*p ∧ z*X ≤ (z+2)*p := by
  obtain ⟨p,h,le,side⟩ := gap _ large
  have cmp : z*(X-p) ≤ X := by
    apply (Nat.pow_le_pow_iff_left (by omega : a≠0)).mp
    rw [mul_pow]
    exact (Nat.mul_le_mul room side).trans_eq (by rw [←pow_add,ab,add_comm d])
  rw [Nat.mul_sub] at cmp
  have half : X ≤ 2*p := by
    have low := Nat.mul_le_mul_right (X-p) big
    rw [Nat.mul_sub z] at low
    omega
  exact ⟨p,h,le,half,by rw [add_mul];omega⟩

theorem size (dp : 0 < d) (ab : a=b+d) (big : 128 ≤ z) :
    ∃ L, z^a ≤ L^d ∧ L^d ≤ 2^d*z^a ∧ z ≤ L := by
  have zp : 0 < z := by omega
  have ex : ∃ t, z^a ≤ t^d := ⟨z^a,Nat.le_self_pow dp.ne' _⟩
  let L := Nat.find ex
  have h : z^a ≤ L^d := Nat.find_spec ex
  have lo : z ≤ L := (Nat.pow_le_pow_iff_left dp.ne').mp
    ((Nat.pow_le_pow_right zp (by omega : d ≤ a)).trans h)
  have last : (L-1)^d ≤ z^a :=
    (lt_of_not_ge (Nat.find_min ex (show L-1<L by omega))).le
  refine ⟨L,h,?_,lo⟩
  calc
    _ ≤ (2*(L-1))^d := Nat.pow_le_pow_left (by omega) _
    _ ≤ _ := by rw [mul_pow];exact Nat.mul_le_mul_left _ last

theorem shape (mp : 0 < m) (zp : 0 < z) (lp : z ≤ L)
    (large : 32*z*L*(m*(2*L)) ≤ n) :
    ∃ v X, 16*z*L ≤ 2^v ∧ 2*L ≤ X ∧ X < 4*L ∧
      m*(2^v*X) ≤ n ∧ n+1 ≤ m*2^v*(X+1) := by
  have lpos : 0 < L := by omega
  have dp : 0 < m*(2*L) := by positivity
  have bound := (Nat.le_div_iff_mul_le dp).mpr large
  let v := Nat.log 2 (n/(m*(2*L)))
  obtain ⟨le,lt⟩ := dyadic _ (lt_of_lt_of_le (by positivity) bound)
  have sz : 16*z*L ≤ 2^v := by
    change _ < 2*2^v at lt
    linarith only [bound,lt]
  have bp : 0 < m*2^v := by positivity
  have f : 2^v*(m*(2*L)) ≤ n := (Nat.le_div_iff_mul_le dp).mp le
  have g : n < 2*2^v*(m*(2*L)) := (Nat.div_lt_iff_lt_mul dp).mp lt
  refine ⟨v,n/(m*2^v),sz,(Nat.le_div_iff_mul_le bp).mpr ?_,
    (Nat.div_lt_iff_lt_mul bp).mpr ?_,?_,?_⟩
  · linarith only [f]
  · linarith only [g]
  · rw [←mul_assoc,mul_comm (m*2^v)]
    exact Nat.div_mul_le_self _ _
  · rw [mul_comm (m*2^v)]
    exact (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_self _)

theorem primary (gap : Wind N a b) (dp : 0 < d) (ab : a=b+d) (big : 128 ≤ z)
    (en : N ≤ z) (room : z^a ≤ L^d) (lp : z ≤ L)
    (lo : 2*L ≤ X) :
    ∃ p, Nat.Prime p ∧ p+1 ≤ X ∧ L ≤ p ∧ z*(X+1) ≤ (z+4)*p := by
  obtain ⟨p,prime,le,half,bd⟩ := near gap dp ab (by omega : N ≤ X-1)
    (room.trans (Nat.pow_le_pow_left (by omega) _)) (by omega)
  have pl : L ≤ p := by omega
  refine ⟨p,prime,by omega,pl,?_⟩
  linarith only [bd,pl,lp,congrArg (fun x => z*x) (Nat.sub_add_cancel (by omega : 1 ≤ X))]

theorem quotient (big : 128 ≤ z) (wide : 16*z*L ≤ B)
    (lp : L ≤ p) (zl : z ≤ L) (hi : p ≤ 4*L) :
    ∃ g, 0 < g ∧ p*g ≤ B ∧ z*B ≤ (z+1)*(p*g) ∧
      14*z^2 ≤ p^2*g ∧ L ≤ p^2*g := by
  have pp : 0 < p := by omega
  have room : 4*z*p ≤ B := by linarith only [wide,Nat.mul_le_mul_left z hi]
  let g := B/p
  have low : 4*z ≤ g := (Nat.le_div_iff_mul_le pp).mpr room
  have gp : 0 < g := by omega
  have up : B < (g+1)*p := (Nat.div_lt_iff_lt_mul pp).mp (Nat.lt_succ_self _)
  have pl : z^2 ≤ p^2 := Nat.pow_le_pow_left (by omega) _
  refine ⟨g,gp,Nat.mul_div_le _ _,?_,Nat.mul_le_mul (by omega : 14 ≤ g) pl |>.trans_eq
    (by rw [mul_comm]),?_⟩
  · linarith only [Nat.mul_le_mul_left z up.le,Nat.mul_le_mul_right p (by omega : z ≤ g)]
  · exact lp.trans ((Nat.le_self_pow (by decide : (2:ℕ)≠0) p).trans
      (Nat.le_mul_of_pos_right _ gp))

theorem squareWidth (bp : 0 < B) (big : 1 < p) :
    spreadWidth B p 2 ≤ B*(p+1) := by
  have e : p^2-1=(p+1)*(p-1) := by
    have q : 1 ≤ p^2 := Nat.one_le_pow _ _ (by omega)
    have h := Nat.sub_add_cancel (by omega : 1 ≤ p)
    linarith only [Nat.sub_add_cancel q,congrArg (fun x => (p+1)*x) h]
  rw [spreadWidth,e,Nat.mul_div_cancel _ (by omega)]
  linarith only [congrArg (fun x => x*(p+1)) (Nat.sub_add_cancel bp),big]

theorem width (gap : Wind N a b) (dp : 0 < d) (ab : a=b+d) (big : 128 ≤ z)
    (en : N ≤ z) (room : z^a ≤ L^d) (lp : z ≤ L) (mp : 0 < m)
    (seed : z*m ≤ (z+1)*M) (large : 32*z*L*(m*(2*L)) ≤ n) :
    ∃ w t, Supply w t ∧ m*w ≤ n ∧ 14*z^2 ≤ t ∧ L ≤ t ∧ z*(n+1) ≤ (z+10)*(M*t) := by
  obtain ⟨v,X,wide,lo,hi,fit,x⟩ := shape mp (by omega) lp large
  obtain ⟨p,prime,small,pl,front⟩ := primary gap dp ab big en room lp lo
  obtain ⟨g,gp,le,side,mt,lt⟩ := quotient big wide pl lp (by omega)
  have bp : 0 < 2^v := by positivity
  have src := (binarySupply v).byPower bp gp prime (by decide : 0 < 1)
    (by decide : 0 < 2) (by rwa [pow_one])
  rw [pow_one] at src
  refine ⟨_,_,src,?_,mt,lt,?_⟩
  · exact (Nat.mul_le_mul_left _ ((squareWidth bp prime.one_lt).trans
      (Nat.mul_le_mul_left _ small))).trans fit
  · have gain : (z+1)*(z+1)*(z+4) ≤ z^2*(z+10) := by nlinarith
    have zp : 0 < z := by omega
    apply Nat.le_of_mul_le_mul_left _ (show 0 < z^2 by positivity)
    linarith only [Nat.mul_le_mul_left (z^3) x,Nat.mul_le_mul (Nat.mul_le_mul seed side) front,
      Nat.mul_le_mul_right (M*(p^2*g)) gain]

end Short
end
end Astra.Hamming
