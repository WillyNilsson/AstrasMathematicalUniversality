module

public import Astra.UniformRate
public import Astra.Targeted

/-!
# Rates for greedily chosen targets

The primary field has order comparable to u^(r+1) and there are at most
a constant times u^(r+2) blocks. The required height is therefore bounded
by a constant times u^((r+1)^2).
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Asymptotics
noncomputable section

def targetDegree (r : ℕ) := (r+1)^2 + 1
def targetBlockCoeff (r : ℕ) := 4*(4+(r+1)*r)*(2*targetFactor r)
def targetCoeff (r : ℕ) :=
  scaleCoeff r (2*targetFactor r) (targetBlockCoeff r) (r+1)

variable {r u n t : ℕ}

theorem targetGrowthLog (rp : 2 ≤ r) (up : 1 ≤ u) (tp : 1 ≤ t) (log : u ≤ 2^t) :
    targetThreshold r u ≤ 2^(targetCoeff r*t*u^((r+1)^2)) := by
  obtain ⟨le,hi⟩ := orderTargets r up
  rw [targetNeed,←mul_assoc] at hi
  have floor : u^(r+1) ≤ targetOrder r u :=
    (Nat.le_mul_of_pos_left _ (show 0 < targetFactor r by unfold targetFactor; positivity)).trans le.le
  have blocks : targetBlocks r u (targetOrder r u) ≤ targetBlockCoeff r*u^(r+2) := by
    apply (Nat.mul_le_mul_left (4*u*(4+(r+1)*r)) hi).trans_eq
    unfold targetBlockCoeff
    ring
  exact binaryGrowth up tp log floor hi blocks (by nlinarith) (by nlinarith) (by ring)

theorem targetGrowth (rp : 2 ≤ r) (up : 1 ≤ u) :
    targetThreshold r u ≤ 2^(targetCoeff r*u^targetDegree r) := by
  rw [targetDegree,pow_succ',←mul_assoc]
  exact targetGrowthLog rp up up Nat.lt_two_pow_self.le

theorem targetSaving (rp : 2 ≤ r) {f : ℕ → ℝ}
    (which : f = exactDensity r ∨ f = ballDensity r) :
    (fun n => f n - 1) =O[atTop] (fun n : ℕ => Real.log n ^ (-((targetDegree r):ℝ)⁻¹)) := by
  have cp : 1 ≤ targetCoeff r := by unfold targetCoeff scaleCoeff;omega
  have dp : 1 ≤ targetDegree r := by unfold targetDegree;omega
  exact logRateOfEstimate cp dp
    (fun _ up n hn => targetBound rp up n ((targetGrowth rp up).trans hn)) which

theorem exactTargetRate (r : ℕ) (rp : 2 ≤ r) :
    (fun n => exactDensity r n - 1) =O[atTop]
      (fun n : ℕ => Real.log n ^ (-((targetDegree r):ℝ)⁻¹)) :=
  targetSaving rp (Or.inl rfl)

theorem ballTargetRate (r : ℕ) (rp : 2 ≤ r) :
    (fun n => ballDensity r n - 1) =O[atTop]
      (fun n : ℕ => Real.log n ^ (-((targetDegree r):ℝ)⁻¹)) :=
  targetSaving rp (Or.inr rfl)

theorem targetTwoDegree : targetDegree 2 = 10 := by decide

end
end Astra.Hamming
