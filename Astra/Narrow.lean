module

public import Astra.Bound
public import Astra.Lift

/-!
# A smaller threshold by a second, binary scale

First make m blocks of width d. A separate field of size 2^v supplies
the remaining scale by interpolation. The original head now only has to
accommodate m in [D,2D), independently of the size of the first field.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Green40Record.RFSpread
open scoped Classical
noncomputable section

variable {m q P a r s k u t d D L : ℕ}

theorem narrowScale (dp : 0 < D) (p : 0 < d) (big : 4*(D*d)^2 ≤ k) :
    ∃ m v : ℕ, 0 < v ∧ D ≤ m ∧ m < 2*D ∧ m*d ≤ 2^v ∧
      m*(d*2^v) ≤ k ∧ k < (m+1)*(d*2^v) := by
  let S := D*d
  have sp : 0 < S := by unfold S; positivity
  have low : 4*S ≤ k/S := (Nat.le_div_iff_mul_le sp).mpr (by
    rw [mul_assoc,←pow_two];exact big)
  let v := Nat.log 2 (k/S)
  obtain ⟨le,lt⟩ := dyadic (k/S) (by omega)
  have size : 2*S ≤ 2^v := by unfold v;omega
  have vp : 0 < v := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at size
    omega
  have lp : 0 < d*2^v := by positivity
  let m := k/(d*2^v)
  have md : D ≤ m := (Nat.le_div_iff_mul_le lp).mpr (by
    rw [←mul_assoc,mul_comm];exact (Nat.le_div_iff_mul_le sp).mp le)
  have mh : m < 2*D := (Nat.div_lt_iff_lt_mul lp).mpr
    (((Nat.div_lt_iff_lt_mul sp).mp lt).trans_eq (by unfold S v; ring))
  have ml : m*d ≤ 2^v := (Nat.mul_le_mul_right d mh.le).trans (by rw [mul_assoc];exact size)
  exact ⟨m,v,vp,md,mh,ml,Nat.div_mul_le_self k _,(Nat.div_lt_iff_lt_mul lp).mp
    (Nat.lt_succ_self m)⟩

theorem scaledPrice (lp : 0 < L) (mr : (u+1)*r ≤ m)
    (tail : k < (m+1)*(d*L))
    (tight : u*(s*m.choose r) ≤ (u+2)*(q*P)) (tc : t ≤ s*d) :
    u^(r+1) * k^r * t ≤ (u+2)^(r+1) * r.factorial * (P*(d^(r+1)*q)*L^r) := by
  apply Nat.le_of_mul_le_mul_right _ lp
  rw [mul_assoc]
  have pc := primaryPrice mr tail tight
    ((Nat.mul_le_mul_right L tc).trans_eq (mul_assoc s d L))
  exact pc.trans_eq (by rw [mul_pow];ring)

def TaggedData (K Y : Type) [Field K] [Fintype K] [AddCommGroup Y] [Fintype Y]
    (m s r a h : ℕ) : Prop :=
  let l := h-2*Fintype.card Y
  ∃ (c : Fin m × (Fin (2*Fintype.card Y+l) → K) → Y × Ambient l K Y (r+1))
    (T E : Finset (Y × Ambient l K Y (r+1))),
    T.card ≤ s * Fintype.card K ^ h ∧
    a*E.card ≤ 2*Fintype.card (Y × Ambient l K Y (r+1)) ∧
    Generates r c T E

theorem assembleTagged {h : ℕ} (K Y B : Type)
    [Field K] [Fintype K] [Module (ZMod 2) K]
    [AddCommGroup Y] [Fintype Y] [Module (ZMod 2) Y]
    [Field B] [Fintype B] [Module (ZMod 2) B]
    (data : TaggedData K Y m s r a h)
    (mr : (u+1)*r ≤ m)
    (price : u*(s*m.choose r) ≤ (u+2)*(Fintype.card K * Fintype.card Y))
    (room : 2*Fintype.card Y ≤ h)
    (labels : m*Fintype.card K^h ≤ Fintype.card B)
    (mk : m*(Fintype.card K^h*Fintype.card B) ≤ k)
    (tail : k < (m+1)*(Fintype.card K^h*Fintype.card B)) :
    Primary r u a k := by
  let l := h - 2*Fintype.card Y
  have leq : 2*Fintype.card Y + l = h := Nat.add_sub_of_le room
  obtain ⟨c,T,E,tc,miss,gen⟩ := data
  let I := Fin m × (Fin (2*Fintype.card Y+l) → K)
  let G := Y × Ambient l K Y (r+1)
  have ic : Fintype.card I = m*Fintype.card K^h := by
    unfold I
    rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,leq]
  have gs : Fintype.card G = Fintype.card Y*((Fintype.card K^h)^(r+1)*Fintype.card K) := by
    unfold G
    rw [Fintype.card_prod,card_ambient l K Y (j:=r+1) (by omega),leq,pow_succ,
      mul_comm (r+1) h,pow_mul]
  obtain ⟨β⟩ := Function.Embedding.nonempty_of_card_le (ic.le.trans labels)
  refine ⟨I × B,G × (Fin r → B),inferInstance,inferInstance,
    inferInstance,inferInstance,lifted r c β,T ×ˢ {0},E ×ˢ univ,?_,gen.lift β,?_,?_⟩
  · rw [Fintype.card_prod,ic,mul_assoc]
    exact mk
  · rw [card_product,card_singleton,mul_one,Fintype.card_prod,Fintype.card_fun,
      Fintype.card_fin,gs]
    exact scaledPrice Fintype.card_pos mr tail price tc
  · rw [card_product,card_univ,Fintype.card_prod,←mul_assoc,←mul_assoc]
    exact Nat.mul_le_mul_right _ miss

theorem liftedAssemble {h : ℕ} (K Y B : Type)
    [Field K] [Fintype K] [Module (ZMod 2) K]
    [AddCommGroup Y] [Fintype Y] [Module (ZMod 2) Y]
    [Field B] [Fintype B] [Module (ZMod 2) B]
    (up : 1 ≤ u)
    (large : r+1 ≤ Fintype.card K) (big : 3*a+1 ≤ Fintype.card K)
    (field : 2*a*u^2*slack r ≤ Fintype.card K)
    (long : 4*a*u*(slack r)^2*(r+1)^2*Fintype.card K ≤ m)
    (mr : (u+1)*r ≤ m) (mp : 0 < m)
    (low : (u+1)*(Fintype.card K * Fintype.card Y) ≤ u*(s*m.choose r))
    (price : u*(s*m.choose r) ≤ (u+2)*(Fintype.card K * Fintype.card Y))
    (lim : (m+s).choose (r+1) ≤ slack r*(Fintype.card K*Fintype.card Y))
    (room : 2*Fintype.card Y ≤ h)
    (labels : m*Fintype.card K^h ≤ Fintype.card B)
    (mk : m*(Fintype.card K^h*Fintype.card B) ≤ k)
    (tail : k < (m+1)*(Fintype.card K^h*Fintype.card B)) :
    Primary r u a k := by
  exact assembleTagged K Y B (s:=s)
    (tagged (s:=s) K Y up mp large big field long low lim room) mr price room labels mk tail

def narrowHeight (r D q : ℕ) := 2*((2*D)^(r+1)/q)

def narrowCutoff (r u a q : ℕ) :=
  let D := minBlocks r u a q
  4*(D*q^narrowHeight r D q)^2

theorem narrowField (K : Type) [Field K] [Fintype K] [Module (ZMod 2) K]
    (up : 1 ≤ u) (ua : u ≤ a)
    (large : r+1 ≤ Fintype.card K) (big : 3*a+1 ≤ Fintype.card K)
    (field : 2*a*u^2*slack r ≤ Fintype.card K) :
    ∀ k ≥ narrowCutoff r u a (Fintype.card K), Primary r u a k := by
  let q := Fintype.card K
  let D := minBlocks r u a q
  let h := narrowHeight r D q
  have dp : 0 < D := by unfold D minBlocks; omega
  have qp : 1 < q := by unfold q;omega
  intro k hk
  obtain ⟨m,v,vp,md,mh,labels,mk,tail⟩ :=
    narrowScale dp (show 0 < q^h by positivity) hk
  have room : 2*(m^(r+1)/q) ≤ h :=
    Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.pow_le_pow_left mh.le _))
  let B := GaloisField 2 v
  let _ : Fintype B := Fintype.ofFinite B
  have ord : Fintype.card B = 2^v := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 v vp.ne'
  unfold D minBlocks at md
  obtain ⟨b,s,bm,low,price,lim⟩ := tune up qp.le
    (by omega : 4*u ≤ m) (by omega) (by omega : 2*r ≤ m)
  let Y := Fin b → ZMod 2
  have size : Fintype.card Y = 2^b := by simp [Y,ZMod.card]
  have bh : 2^b ≤ m^(r+1)/q := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr
    (by rw [mul_comm];exact bm)
  exact liftedAssemble (s:=s) K Y B up large big field
    (by change 4*a*u*(slack r)^2*(r+1)^2*q ≤ m; omega)
    (by omega : (u+1)*r ≤ m) (by omega) (by rw [size]; exact low)
    (by rw [size]; exact price) (by rw [size];exact lim) (by omega : 2*Fintype.card Y ≤ h)
    (by rw [ord];exact labels) (by rw [ord];exact mk) (by rw [ord];exact tail)

theorem narrowPrimary (r : ℕ) (up : 1 ≤ u) (ua : u ≤ a) :
    ∀ k ≥ narrowCutoff r u a (fieldOrder r u a), Primary r u a k := by
  let b := Nat.log 2 (fieldNeed r u a)+1
  let K := GaloisField 2 b
  let _ : Fintype K := Fintype.ofFinite K
  have order : Fintype.card K = fieldOrder r u a := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 b (Nat.succ_ne_zero _)
  have large := (orderRange r u a).1
  unfold fieldNeed at large
  rw [←order]
  exact narrowField K up ua (by omega) (by omega) (by omega)

def narrowThreshold (r u : ℕ) :=
  let a := accuracy u r
  2*u*r + 2*narrowCutoff r u a (fieldOrder r u a)

/-- The same uniform excess at a smaller sufficient length. -/
theorem narrowBound (rp : 1 ≤ r) (up : 1 ≤ u) :
    ∀ n ≥ narrowThreshold r u, ∃ C : Finset (Word n), Exact r C ∧
      u^(2*r+1)*(n+r)^r*C.card ≤ (u+4)^(2*r+1)*r.factorial*2^n := by
  have ua : u ≤ accuracy u r := Nat.le_mul_of_pos_right _ (by positivity)
  have ok := narrowPrimary r up ua
  intro n hn
  unfold narrowThreshold at hn
  obtain ⟨k,d,kl,len,fit,res⟩ := splitLength up rp hn
  exact finiteCover (ok k kl) len fit res

end
end Astra.Hamming
