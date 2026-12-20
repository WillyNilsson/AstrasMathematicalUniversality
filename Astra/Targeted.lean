module

public import Astra.Matching
public import Astra.Narrow
public import Astra.Growth

/-!
# An effective construction using chosen target labels

Above radius one a field of order O_r(u^(r+1)) suffices. The column
budget is O_r(u q). All counts and cutoffs are effective.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Green40Record.RFSpread Real
open scoped Classical
noncomputable section

variable {m q P a r s k u t d D L : ℕ}

/-- A version of tune retaining the bound on the number of collisions. -/
theorem tuneTargets (ap : 1 ≤ a) (qp : 1 ≤ q)
    (ma : 4*a ≤ m) (mq : 2*q ≤ m) (mr : 2*r ≤ m) :
    ∃ b s : ℕ, q*2^b ≤ m^(r+1) ∧
      (a+1)*(q*2^b) ≤ a*(s*m.choose r) ∧ a*(s*m.choose r) ≤ (a+2)*(q*2^b) ∧
      m*m.choose r ≤ 4*(q*2^b) := by
  let M := m.choose r
  have mp : 0 < M := Nat.choose_pos (by omega)
  let x := m*M/(2*q)
  have dp : 0 < 2*q := by omega
  have xp : 1 ≤ x := (Nat.le_div_iff_mul_le dp).mpr (by
    rw [one_mul]; exact mq.trans (Nat.le_mul_of_pos_right _ mp))
  let b := Nat.log 2 x
  obtain ⟨lo,hi⟩ := dyadic x xp
  have lower : 2*(q*2^b) ≤ m*M := by
    rw [←mul_assoc,mul_comm]
    exact (Nat.le_div_iff_mul_le dp).mp lo
  have upper : m*M ≤ 4*(q*2^b) := by
    have e : m*M < 2*2^b*(2*q) := (Nat.div_lt_iff_lt_mul dp).mp hi
    exact e.le.trans_eq (by ring)
  have close : a*M ≤ q*2^b := by
    have e := (Nat.mul_le_mul_right M ma).trans upper
    rw [mul_assoc] at e
    omega
  have ok : (a+1)*(q*2^b) ≤ a*(m*M) :=
    calc
      _ ≤ (2*a)*(q*2^b) := Nat.mul_le_mul_right _ (by omega)
      _ = a*(2*(q*2^b)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ lower
  have poss : ∃ t : ℕ, (a+1)*(q*2^b) ≤ a*(t*M) := ⟨m,ok⟩
  let s := Nat.find poss
  have last : a*(s*M) ≤ (a+2)*(q*2^b) := by
    by_cases zero : s = 0
    · simp [zero]
    have prev : a*((s-1)*M) < (a+1)*(q*2^b) :=
      lt_of_not_ge (Nat.find_min poss (show s-1 < s by omega))
    calc
      _ = a*((s-1)*M) + a*M := by rw [←mul_add,←add_one_mul,Nat.sub_add_cancel (by omega : 1 ≤ s)]
      _ ≤ (a+1)*(q*2^b) + q*2^b := Nat.add_le_add prev.le close
      _ = _ := by ring
  refine ⟨b,s,?_,Nat.find_spec poss,last,upper⟩
  calc
    _ ≤ m*M := by omega
    _ ≤ m*m^r := Nat.mul_le_mul_left _ (Nat.choose_le_pow m r)
    _ = _ := (pow_succ' m r).symm

def targetFactor (r : ℕ) := 3*aCoeff r + r + 2 + 20*(8*r*r + (r+1))
def targetNeed (r u : ℕ) := targetFactor r * u^(r+1)
def targetOrder (r u : ℕ) := 2^(Nat.log 2 (targetNeed r u)+1)
def targetBlocks (r u q : ℕ) := 4*u*(4+(r+1)*r)*q

theorem orderTargets (r : ℕ) (up : 1 ≤ u) :
    targetNeed r u < targetOrder r u ∧ targetOrder r u ≤ 2*targetNeed r u := by
  have p : 0 < targetNeed r u := by unfold targetNeed targetFactor; positivity
  obtain ⟨le,lt⟩ := dyadic _ p
  unfold targetOrder
  rw [pow_succ']
  exact ⟨lt,Nat.mul_le_mul_left _ le⟩

theorem targetCosts (rp : 2 ≤ r) (up : 1 ≤ u) (big : targetNeed r u ≤ q) :
    3*accuracy u r + 1 ≤ q ∧ r+1 ≤ q ∧
    20*u^2*(8*r*r+(r+1)*u) ≤ q := by
  have lo : 1 ≤ u^(r+1) := Nat.one_le_pow _ _ up
  have p1 : u^2 ≤ u^(r+1) := Nat.pow_le_pow_right up (by omega)
  have p2 : u^3 ≤ u^(r+1) := Nat.pow_le_pow_right up (by omega)
  have top : 20*u^2*(8*r*r+(r+1)*u) ≤ 20*(8*r*r+(r+1))*u^(r+1) := by
    calc
      _ = 20*(8*r*r)*u^2 + 20*(r+1)*u^3 := by ring
      _ ≤ 20*(8*r*r)*u^(r+1) + 20*(r+1)*u^(r+1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ p1) (Nat.mul_le_mul_left _ p2)
      _ = _ := by ring
  have rt : r+2 ≤ (r+2)*u^(r+1) := Nat.le_mul_of_pos_right _ lo
  rw [targetNeed,targetFactor,add_mul,(show 3*aCoeff r+r+2=3*aCoeff r+(r+2) by omega),
    add_mul, mul_assoc 3,←accuracy_eq] at big
  omega

theorem targetMiss (up : 1 ≤ u) (large : 20*u^2*(8*r*r+(r+1)*u) ≤ q) :
    (accuracy u r : ℝ) ≤ exp (q/(20*(u:ℝ)^2)) := by
  have p : (0:ℝ) < u := by exact_mod_cast up
  have le (t : ℝ) : t ≤ exp t := by linarith [add_one_le_exp t]
  have h : (8:ℝ)*r*r+(r+1:ℝ)*u ≤ q/(20*(u:ℝ)^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm]
    exact_mod_cast large
  rw [accuracy_eq,aCoeff]
  push_cast
  apply le_trans _ (exp_le_exp.mpr h)
  rw [exp_add,mul_comm (8*(r:ℝ)),exp_natCast_mul,show (r:ℝ)+1 = ((r+1:ℕ):ℝ) by simp,exp_natCast_mul]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) (le _) _)
    (pow_le_pow_left₀ (by positivity) (le _) _) (by positivity) (by positivity)

theorem targetedData {h : ℕ} (K Y : Type) [Field K] [Fintype K]
    [AddCommGroup Y] [Fintype Y]
    (rp : 2 ≤ r) (up : 1 ≤ u) (mp : 0 < m)
    (big : targetNeed r u ≤ Fintype.card K)
    (room : m*m.choose r ≤ 4*(Fintype.card K*Fintype.card Y))
    (long : targetBlocks r u (Fintype.card K) ≤ m)
    (low : (u+1)*(Fintype.card K*Fintype.card Y) ≤ u*(s*m.choose r))
    (ht : 2*Fintype.card Y ≤ h) :
    TaggedData K Y m s r (accuracy u r) h := by
  obtain ⟨size,large,cost⟩ := targetCosts rp up big
  obtain ⟨w,B,P,hb,ok⟩ := targetedHeads Y (by omega : 1 ≤ r) mp up room long low
  have miss : accuracy u r * B.card ≤ Fintype.card Y := by
    have le := mul_le_mul_of_nonneg_left (targetMiss up cost) (Nat.cast_nonneg (α:=ℝ) B.card)
    rw [mul_comm]
    exact_mod_cast le.trans hb
  let l := h-2*Fintype.card Y
  have eq : 2*Fintype.card Y + l = h := Nat.add_sub_of_le ht
  obtain ⟨w',bound⟩ := place l K (by omega : 1 ≤ r+1) large size (u:=w) (P:=P) miss ok
  obtain ⟨c,T,price,gen⟩ := splitTargets w' r
  rw [Fintype.card_fun,Fintype.card_fin,eq] at price
  exact ⟨c,T,_,price,bound,gen⟩

theorem enoughBlocks (up : 1 ≤ u) (qp : r+1 ≤ q)
    (long : targetBlocks r u q ≤ m) :
    4*u ≤ m ∧ 2*q ≤ m ∧ 2*r ≤ m ∧ (u+1)*r ≤ m := by
  have b : 4*u*q ≤ m :=
    (Nat.mul_le_mul_right q (Nat.le_mul_of_pos_right _ (show 0 < 4+(r+1)*r by omega))).trans long
  have e : 4*u ≤ 4*u*q := Nat.le_mul_of_pos_right _ (by omega)
  have f : 2*q ≤ 4*u*q := Nat.mul_le_mul_right _ (by omega)
  exact ⟨e.trans b,f.trans b,by omega,(Nat.mul_le_mul (by omega : u+1 ≤ 4*u)
    (by omega : r ≤ q)).trans b⟩

def targetCutoff (r u q : ℕ) :=
  let D := targetBlocks r u q
  4*(D*q^narrowHeight r D q)^2

theorem targetField (K : Type) [Field K] [Fintype K] [Module (ZMod 2) K]
    (rp : 2 ≤ r) (up : 1 ≤ u)
    (big : targetNeed r u ≤ Fintype.card K) :
    ∀ k ≥ targetCutoff r u (Fintype.card K), Primary r u (accuracy u r) k := by
  let q := Fintype.card K
  let D := targetBlocks r u q
  let h := narrowHeight r D q
  have qp : r+1 ≤ q := (targetCosts rp up big).2.1
  have pos : 0 < q := by omega
  have dp : 0 < D := by unfold D targetBlocks; positivity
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
  obtain ⟨a1,a2,a3,mr⟩ := enoughBlocks up qp md
  obtain ⟨b,s,bm,low,price,space⟩ := tuneTargets up pos a1 a2 a3
  let Y := Fin b → ZMod 2
  have size : Fintype.card Y = 2^b := by simp [Y,ZMod.card]
  have bh : 2^b ≤ m^(r+1)/q := (Nat.le_div_iff_mul_le pos).mpr
    (by rw [mul_comm];exact bm)
  have ht : 2*Fintype.card Y ≤ h := by omega
  have data := targetedData (s:=s) (m:=m) K Y rp up (by omega) big
    (by rw [size];exact space) md (by rw [size];exact low) ht
  exact assembleTagged K Y B data mr (by rw [size];exact price) ht
    (by rw [ord];exact labels) (by rw [ord];exact mk) (by rw [ord];exact tail)

theorem targetPrimary (rp : 2 ≤ r) (up : 1 ≤ u) :
    ∀ k ≥ targetCutoff r u (targetOrder r u), Primary r u (accuracy u r) k := by
  let b := Nat.log 2 (targetNeed r u)+1
  let K := GaloisField 2 b
  let _ : Fintype K := Fintype.ofFinite K
  have order : Fintype.card K = targetOrder r u := by
    rw [←Nat.card_eq_fintype_card]
    exact GaloisField.card 2 b (Nat.succ_ne_zero _)
  rw [←order]
  exact targetField K rp up (by rw [order];exact (orderTargets r up).1.le)

def targetThreshold (r u : ℕ) :=
  2*u*r + 2*targetCutoff r u (targetOrder r u)

/-- An all-length bound using the exponential tail for deficient rows. -/
theorem targetBound (rp : 2 ≤ r) (up : 1 ≤ u) :
    ∀ n ≥ targetThreshold r u, ∃ C : Finset (Word n), Exact r C ∧
      u^(2*r+1)*(n+r)^r*C.card ≤ (u+4)^(2*r+1)*r.factorial*2^n := by
  intro n hn
  unfold targetThreshold at hn
  obtain ⟨k,d,kl,len,fit,res⟩ := splitLength up (by omega : 1 ≤ r) hn
  exact finiteCover (targetPrimary rp up k kl) len fit res

end
end Astra.Hamming
