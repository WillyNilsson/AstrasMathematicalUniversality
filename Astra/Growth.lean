module

public import Astra.Limits

/-!
# Size of the threshold

All constants below are effective. The field size grows as u^(r+3),
and the minimum number of blocks as u^(2r+5). The division by the field
order in the head count compensates for the change of logarithm base.
-/
@[expose] public section

namespace Astra.Hamming

/-- The denominator of the log-saving exponent. -/
def degree (r : ℕ) := (3*r+8)*(r+1)

def aCoeff (r : ℕ) := (8*r)^r
def qCoeff (r : ℕ) := 2 * fieldNeed r 1 (aCoeff r)
def dCoeff (r : ℕ) := minBlocks r 1 (aCoeff r) (qCoeff r)
def coeff (r : ℕ) := 2*r + 2 + dCoeff r + 2*(qCoeff r*dCoeff r)^(r+1)

variable {r u : ℕ}

theorem accuracy_eq (r u : ℕ) : accuracy u r = aCoeff r * u^(r+1) := by
  unfold accuracy aCoeff
  rw [show 8*u*r = (8*r)*u by ring,mul_pow,pow_succ]
  ring

theorem fieldGrowth (r : ℕ) (up : 1 ≤ u) :
    fieldOrder r u (accuracy u r) ≤ qCoeff r * u^(r+3) := by
  apply (orderRange ..).2.trans
  rw [accuracy_eq,qCoeff,mul_assoc]
  apply Nat.mul_le_mul_left
  unfold fieldNeed
  rw [add_mul,add_mul,add_mul]
  have h : u^(r+1) ≤ u^(r+3) := Nat.pow_le_pow_right up (by omega)
  have p := Nat.one_le_pow (r+3) u up
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
  · exact le_of_eq (by ring)
  · rw [←mul_assoc]
    exact (Nat.mul_le_mul_left (3*aCoeff r) h).trans_eq (by ring)
  · exact Nat.le_mul_of_pos_right _ p
  · exact Nat.le_mul_of_pos_right _ p

theorem blockGrowth (r : ℕ) (up : 1 ≤ u) :
    minBlocks r u (accuracy u r) (fieldOrder r u (accuracy u r)) ≤ dCoeff r * u^(2*r+5) := by
  have q := fieldGrowth r up
  have h : u^(r+3) ≤ u^(2*r+5) := Nat.pow_le_pow_right up (by omega)
  have a : accuracy u r ≤ aCoeff r*u^(2*r+5) := by
    rw [accuracy_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right up (by omega))
  have p : 1 ≤ u^(2*r+5) := Nat.one_le_pow _ _ up
  have b : u ≤ u^(2*r+5) := Nat.le_self_pow (by omega) _
  unfold dCoeff minBlocks
  simp only [add_mul _ _ (u^(2*r+5))]
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (Nat.le_mul_of_pos_right _ p) ?_) ?_) (Nat.le_mul_of_pos_right _ p)) ?_) ?_
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ a
  · rw [mul_assoc]
    exact Nat.mul_le_mul_left _ (q.trans (Nat.mul_le_mul_left _ h))
  · calc
      _ ≤ (u^(2*r+5)+u^(2*r+5))*r := Nat.mul_le_mul_right _ (Nat.add_le_add b p)
      _ = _ := by ring
  · apply (Nat.mul_le_mul_left _ q).trans
    rw [accuracy_eq]
    exact le_of_eq (by ring)

theorem cutoffGrowth (r u a q : ℕ) :
    cutoff r u a q ≤ 2^(minBlocks r u a q + 2*(q*minBlocks r u a q)^(r+1)) := by
  let D := minBlocks r u a q
  let H := 2*((q*D)^(r+1)/q)
  calc
    _ ≤ 2^D * (2^q)^H := Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.pow_le_pow_left Nat.lt_two_pow_self.le H)
    _ = 2^(D+q*H) := by rw [←pow_mul,←pow_add]
    _ ≤ _ := by
      apply Nat.pow_le_pow_right (by decide)
      apply Nat.add_le_add_left
      unfold H
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left 2 (Nat.mul_div_le _ _)

theorem thresholdGrowth (r : ℕ) (up : 1 ≤ u) :
    threshold r u ≤ 2^(coeff r * u^degree r) := by
  let a := accuracy u r
  let q := fieldOrder r u a
  let D := minBlocks r u a q
  let B := D + 2*(q*D)^(r+1)
  have d : 2*r+5 ≤ degree r := by unfold degree; nlinarith
  have x : D ≤ dCoeff r * u^(degree r) :=
    (blockGrowth r up).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right up d))
  have y : (q*D)^(r+1) ≤ (qCoeff r*dCoeff r)^(r+1) * u^(degree r) := by
    apply (Nat.pow_le_pow_left (Nat.mul_le_mul (fieldGrowth r up) (blockGrowth r up)) (r+1)).trans
    rw [mul_mul_mul_comm,←pow_add,show r+3+(2*r+5)=3*r+8 by omega,mul_pow,←pow_mul]
    exact le_rfl
  have step : 2*u*r + 2*cutoff r u a q ≤ 2^(2*u*r+2+B) := by
    have e : cutoff r u a q ≤ 2^B := cutoffGrowth ..
    have e' : 1 ≤ 2^B := Nat.one_le_pow _ _ (by decide)
    calc
      _ ≤ (2*u*r+2)*2^B := by
        rw [add_mul]
        exact Nat.add_le_add (Nat.le_mul_of_pos_right _ e') (Nat.mul_le_mul_left _ e)
      _ ≤ (2^(2*u*r+2))*2^B := Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
      _ = _ := (pow_add _ _ _).symm
  apply step.trans
  apply Nat.pow_le_pow_right (by decide)
  have u' : u ≤ u^(degree r) := Nat.le_self_pow (by omega) _
  have p : 1 ≤ u^(degree r) := by omega
  unfold coeff B
  rw [add_mul,add_mul,add_mul,add_assoc _ (dCoeff r * _)]
  refine Nat.add_le_add (Nat.add_le_add ?_ (Nat.le_mul_of_pos_right _ p))
    (Nat.add_le_add x ?_)
  · exact (Nat.mul_le_mul_right r (Nat.mul_le_mul_left 2 u')).trans_eq (by ring)
  · rw [mul_assoc];exact Nat.mul_le_mul_left _ y

end Astra.Hamming
