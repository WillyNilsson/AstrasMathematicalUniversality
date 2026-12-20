module

public import Astra.Tagged

/-!
# Choosing the number of targets

Fix a reciprocal error parameter a and a field size q. Varying the number
of targets allows every sufficiently large primary length, while the
syndrome head group must have a power of two as its order.
-/
@[expose] public section

namespace Astra.Hamming

/-- Slack for bounding the number of all supports by a multiple of qP. -/
def slack (r : ℕ) := 2^(r+1) * 2^r * 4

variable {m q P a r s k : ℕ}

theorem dyadic (x : ℕ) (xp : 0 < x) :
    2 ^ Nat.log 2 x ≤ x ∧ x < 2 * 2 ^ Nat.log 2 x := by
  exact ⟨Nat.pow_log_le_self _ xp.ne',by
    simpa only [pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) x⟩

theorem upperAll (size : 2*r ≤ m) (sm : s ≤ m)
    (room : m*m.choose r ≤ 4*(q*P)) :
    (m+s).choose (r+1) ≤ slack r * (q*P) := by
  have fac := Nat.descFactorial_le_pow (m+s) (r+1)
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.factorial_succ] at fac
  have low := Nat.pow_sub_le_descFactorial m r
  rw [Nat.descFactorial_eq_factorial_mul_choose] at low
  have pw : m^r ≤ 2^r * (r.factorial * m.choose r) := by
    calc
      _ ≤ (2*(m+1-r))^r := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ low
  apply Nat.le_of_mul_le_mul_left _ (Nat.factorial_pos r)
  calc
    _ ≤ (r+1) * r.factorial * (m+s).choose (r+1) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))
    _ ≤ (m+s)^(r+1) := fac
    _ ≤ (2*m)^(r+1) := Nat.pow_le_pow_left (by omega) _
    _ = 2^(r+1)*m*m^r := by rw [mul_pow,pow_succ' m,mul_assoc]
    _ ≤ 2^(r+1)*m*(2^r*(r.factorial*m.choose r)) := Nat.mul_le_mul_left _ pw
    _ = r.factorial*(2^(r+1)*2^r)*(m*m.choose r) := by ring
    _ ≤ r.factorial*(2^(r+1)*2^r)*(4*(q*P)) := Nat.mul_le_mul_left _ room
    _ = _ := by unfold slack; ring

/-- Choose a dyadic P below m binom(m,r)/(2q), then the least target count
which gives the requested margin above qP. -/
theorem tune (ap : 1 ≤ a) (qp : 1 ≤ q)
    (ma : 4*a ≤ m) (mq : 2*q ≤ m) (mr : 2*r ≤ m) :
    ∃ b s : ℕ, q*2^b ≤ m^(r+1) ∧
      (a+1)*(q*2^b) ≤ a*(s*m.choose r) ∧ a*(s*m.choose r) ≤ (a+2)*(q*2^b) ∧
      (m+s).choose (r+1) ≤ slack r*(q*2^b) := by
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
  have sm : s ≤ m := Nat.find_min' poss ok
  have last : a*(s*M) ≤ (a+2)*(q*2^b) := by
    by_cases zero : s = 0
    · simp [zero]
    have prev : a*((s-1)*M) < (a+1)*(q*2^b) :=
      lt_of_not_ge (Nat.find_min poss (show s-1 < s by omega))
    calc
      _ = a*((s-1)*M) + a*M := by rw [←mul_add,←add_one_mul,Nat.sub_add_cancel (by omega : 1 ≤ s)]
      _ ≤ (a+1)*(q*2^b) + q*2^b := Nat.add_le_add prev.le close
      _ = _ := by ring
  refine ⟨b,s,?_,Nat.find_spec poss,last,upperAll mr sm upper⟩
  calc
    _ ≤ m*M := by omega
    _ ≤ m*m^r := Nat.mul_le_mul_left _ (Nat.choose_le_pow m r)
    _ = _ := (pow_succ' m r).symm

/-- Write k as m full blocks of length q^h and a remainder. We can
force h above a threshold depending on all possible m at once. -/
theorem scale {D : ℕ} (dp : 0 < D) (qp : 1 < q)
    (large : D*q^(2*((q*D)^(r+1)/q)) ≤ k) :
    ∃ m h : ℕ, D ≤ m ∧ 2*(m^(r+1)/q) ≤ h ∧ m*q^h ≤ k ∧ k < (m+1)*q^h := by
  let h := Nat.log q (k/D)
  have low : q^(2*((q*D)^(r+1)/q)) ≤ k/D :=
    (Nat.le_div_iff_mul_le dp).mpr (by rw [mul_comm]; exact large)
  have high : 2*((q*D)^(r+1)/q) ≤ h := Nat.le_log_of_pow_le qp low
  have p : 0 < k/D := lt_of_lt_of_le (by positivity) low
  have small : q^h ≤ k/D := Nat.pow_log_le_self q p.ne'
  have nextPow : k/D < q^h*q := by
    rw [←pow_succ]; exact Nat.lt_pow_succ_log_self qp _
  have p' : 0 < q^h := by positivity
  let m := k/q^h
  have md : D ≤ m := (Nat.le_div_iff_mul_le p').mpr
    (by rw [mul_comm];exact (Nat.le_div_iff_mul_le dp).mp small)
  have mb : m < q*D := (Nat.div_lt_iff_lt_mul p').mpr
    (((Nat.div_lt_iff_lt_mul dp).mp nextPow).trans_eq (by ring))
  exact ⟨m,h,md,(Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.pow_le_pow_left mb.le _))).trans high,
    Nat.div_mul_le_self k _,(Nat.div_lt_iff_lt_mul p').mp (Nat.lt_succ_self m)⟩

end Astra.Hamming
