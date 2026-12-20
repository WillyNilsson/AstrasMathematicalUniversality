module

public import Astra.Parameters

/-!
# An almost-cover at each sufficiently large length

All estimates use natural numbers. The price and the missed fraction can
be controlled independently, so the second can pay for a short reserve.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Green40Record.RFSpread
open scoped Classical
noncomputable section

variable {m q P a r s k u t d : ℕ}

theorem primaryPrice (mr : (u+1)*r ≤ m)
    (tail : k < (m+1)*d)
    (tight : u*(s*m.choose r) ≤ (u+2)*(q*P)) (tc : t ≤ s*d) :
    u^(r+1) * k^r * t ≤ (u+2)^(r+1) * r.factorial * (P*(d^(r+1)*q)) := by
  have fit : u*(m+1) ≤ (u+2)*(m+1-r) := by
    rw [add_mul,one_mul] at mr
    have e : m+1-r+r = m+1 := by omega
    nlinarith [congrArg (u * ·) e]
  have low := Nat.pow_sub_le_descFactorial m r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at low
  have power : (u*k)^r ≤ (u+2)^r * d^r * (r.factorial * m.choose r) := by
    calc
      _ ≤ ((u+2)*d*(m+1-r))^r := by
        apply Nat.pow_le_pow_left
        exact (Nat.mul_le_mul_left u tail.le).trans (by
          rw [←mul_assoc]
          exact (Nat.mul_le_mul_right d fit).trans_eq (by ring))
      _ ≤ _ := by rw [mul_pow,mul_pow];exact Nat.mul_le_mul_left _ low
  calc
    _ = (u*k)^r * (u*t) := by rw [mul_pow,pow_succ];ring
    _ ≤ ((u+2)^r*d^r*(r.factorial*m.choose r))*(u*(s*d)) :=
      Nat.mul_le_mul power (Nat.mul_le_mul_left _ tc)
    _ = (u+2)^r*r.factorial*d^(r+1)*(u*(s*m.choose r)) := by ring
    _ ≤ (u+2)^r*r.factorial*d^(r+1)*((u+2)*(q*P)) := Nat.mul_le_mul_left _ tight
    _ = _ := by ring

/-- An almost-cover with a primary length budget k. The word construction
can fill any unused coordinates with zero columns. -/
def Primary (r u a k : ℕ) : Prop :=
  ∃ (I G : Type) (_ : Fintype I) (_ : AddCommGroup G) (_ : Fintype G)
    (_ : Module (ZMod 2) G) (c : I → G) (T E : Finset G),
      Fintype.card I ≤ k ∧ Generates r c T E ∧
      u^(r+1)*k^r*T.card ≤ (u+2)^(r+1)*r.factorial*Fintype.card G ∧
      a*E.card ≤ 2*Fintype.card G

def minBlocks (r u a q : ℕ) :=
  1 + 4*a + 2*q + 2*r + (u+1)*r + 4*a*u*(slack r)^2*(r+1)^2*q

theorem assemble {h : ℕ} (K Y : Type) [Field K] [Fintype K] [Module (ZMod 2) K]
    [AddCommGroup Y] [Fintype Y] [Module (ZMod 2) Y]
    (up : 1 ≤ u)
    (large : r+1 ≤ Fintype.card K) (big : 3*a+1 ≤ Fintype.card K)
    (field : 2*a*u^2*slack r ≤ Fintype.card K)
    (long : 4*a*u*(slack r)^2*(r+1)^2*Fintype.card K ≤ m)
    (mr : (u+1)*r ≤ m) (mp : 0 < m)
    (low : (u+1)*(Fintype.card K * Fintype.card Y) ≤ u*(s*m.choose r))
    (price : u*(s*m.choose r) ≤ (u+2)*(Fintype.card K * Fintype.card Y))
    (lim : (m+s).choose (r+1) ≤ slack r*(Fintype.card K*Fintype.card Y))
    (room : 2*Fintype.card Y ≤ h)
    (mk : m*Fintype.card K^h ≤ k) (tail : k < (m+1)*Fintype.card K^h) :
    Primary r u a k := by
  let l := h - 2*Fintype.card Y
  have leq : 2*Fintype.card Y + l = h := Nat.add_sub_of_le room
  obtain ⟨c,T,E,tc,miss,gen⟩ := tagged (s:=s) K Y up (by omega)
    large big field long low lim room
  let G := Y × Ambient l K Y (r+1)
  have gs : Fintype.card G = Fintype.card Y*((Fintype.card K^h)^(r+1)*Fintype.card K) := by
    unfold G
    rw [Fintype.card_prod,card_ambient l K Y (j:=r+1) (by omega),leq,pow_succ,
      mul_comm (r+1) h,pow_mul]
  refine ⟨Fin m × (Fin (2*Fintype.card Y+l) → K),G,inferInstance,inferInstance,
    inferInstance,inferInstance,c,T,E,?_,gen,?_,miss⟩
  · rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,leq]
    exact mk
  · rw [gs]
    exact primaryPrice mr tail price tc

def cutoff (r u a q : ℕ) :=
  let D := minBlocks r u a q
  D*q^(2*((q*D)^(r+1)/q))

theorem primaryField (K : Type) [Field K] [Fintype K] [Module (ZMod 2) K]
    (up : 1 ≤ u) (ua : u ≤ a)
    (large : r+1 ≤ Fintype.card K) (big : 3*a+1 ≤ Fintype.card K)
    (field : 2*a*u^2*slack r ≤ Fintype.card K) :
    ∀ k ≥ cutoff r u a (Fintype.card K), Primary r u a k := by
  let q := Fintype.card K
  let D := minBlocks r u a q
  have dp : 0 < D := by unfold D minBlocks; omega
  have qp : 1 < q := by unfold q;omega
  intro k hk
  obtain ⟨m,h,md,mh,mk,tail⟩ := scale (r:=r) dp qp hk
  unfold D minBlocks at md
  obtain ⟨b,s,bm,low,price,lim⟩ := tune up qp.le
    (by omega : 4*u ≤ m) (by omega) (by omega : 2*r ≤ m)
  let Y := Fin b → ZMod 2
  have size : Fintype.card Y = 2^b := by simp [Y,ZMod.card]
  have bh : 2^b ≤ m^(r+1)/q := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr
    (by rw [mul_comm];exact bm)
  exact assemble (s:=s) K Y up large big field
    (by change 4*a*u*(slack r)^2*(r+1)^2*q ≤ m; omega)
    (by omega : (u+1)*r ≤ m) (by omega) (by rw [size]; exact low)
    (by rw [size]; exact price) (by rw [size];exact lim) (by omega : 2*Fintype.card Y ≤ h)
    mk tail

def fieldNeed (r u a : ℕ) := 2*a*u^2*slack r + 3*a + (r+1) + 1

def fieldOrder (r u a : ℕ) := 2^(Nat.log 2 (fieldNeed r u a)+1)

theorem orderRange (r u a : ℕ) : fieldNeed r u a < fieldOrder r u a ∧
    fieldOrder r u a ≤ 2*fieldNeed r u a := by
  obtain ⟨low,high⟩ := dyadic (fieldNeed r u a) (by unfold fieldNeed;omega)
  unfold fieldOrder
  rw [pow_succ']
  exact ⟨high,Nat.mul_le_mul_left _ low⟩

/-- The order of quantifiers is essential. After fixing u and a, k runs
through *every* sufficiently large integer. -/
theorem primary (r : ℕ) (up : 1 ≤ u) (ua : u ≤ a) :
    ∀ k ≥ cutoff r u a (fieldOrder r u a), Primary r u a k := by
  let b := Nat.log 2 (fieldNeed r u a)+1
  let K := GaloisField 2 b
  let _ : Fintype K := Fintype.ofFinite K
  have order : Fintype.card K = fieldOrder r u a := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 b (Nat.succ_ne_zero _)
  have large := (orderRange r u a).1
  unfold fieldNeed at large
  rw [←order]
  exact primaryField K up ua (by omega) (by omega) (by omega)

end
end Astra.Hamming
