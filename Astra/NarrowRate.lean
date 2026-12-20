module

public import Astra.UniformRate

/-!
# Logarithmic savings from a second field

For fixed r the block count is O(u^(2r+5)). The height is at most
twice the (r+1)-st power of twice that count divided by q, where
q is comparable to u^(r+3). We spend one more power of u to control
the change of logarithm base.
-/
@[expose] public section

namespace Astra.Hamming
open Finset Filter Asymptotics
noncomputable section

def heightDegree (r : ℕ) := (2*r+5)*r+r+2
def narrowDegree (r : ℕ) := heightDegree r + 1
def narrowCoeff (r : ℕ) := scaleCoeff r (qCoeff r) (dCoeff r) (r+3)

variable {u r n d : ℕ}

theorem narrowDegree_eq (r : ℕ) : narrowDegree r = 2*r^2 + 6*r + 3 := by
  unfold narrowDegree heightDegree
  ring

theorem orderFloor (rp : 1 ≤ r) (u : ℕ) :
    u^(r+3) ≤ fieldOrder r u (accuracy u r) := by
  apply le_trans _ (orderRange ..).1.le
  have p : 0 < 2 * aCoeff r * slack r := by unfold aCoeff slack; positivity
  calc
    _ ≤ 2 * aCoeff r * slack r * u^(r+3) := Nat.le_mul_of_pos_left _ p
    _ = 2 * accuracy u r * u^2 * slack r := by rw [accuracy_eq]; ring
    _ ≤ _ := by unfold fieldNeed; omega

theorem narrowGrowth (rp : 1 ≤ r) (up : 1 ≤ u) :
    narrowThreshold r u ≤ 2^(narrowCoeff r * u^narrowDegree r) := by
  rw [narrowDegree,pow_succ',←mul_assoc]
  exact binaryGrowth up up Nat.lt_two_pow_self.le (orderFloor rp u) (fieldGrowth r up)
    (blockGrowth r up) (by unfold heightDegree; omega) (by unfold heightDegree; nlinarith)
    (by unfold heightDegree;ring)

theorem narrowSaving (rp : 1 ≤ r) {f : ℕ → ℝ}
    (which : f = exactDensity r ∨ f = ballDensity r) :
    (fun n => f n - 1) =O[atTop] (fun n : ℕ => Real.log n ^ (-((narrowDegree r):ℝ)⁻¹)) := by
  have cp : 1 ≤ narrowCoeff r := by unfold narrowCoeff scaleCoeff;omega
  have dp : 1 ≤ narrowDegree r := by unfold narrowDegree;omega
  exact logRateOfEstimate cp dp
    (fun _ up n hn => narrowBound rp up n ((narrowGrowth rp up).trans hn)) which

/-- Saving for the exact-sphere density, with d=2r²+6r+3. -/
theorem exactNarrowRate (r : ℕ) (rp : 1 ≤ r) :
    (fun n => exactDensity r n - 1) =O[atTop]
      (fun n : ℕ => Real.log n ^ (-((narrowDegree r):ℝ)⁻¹)) :=
  narrowSaving rp (Or.inl rfl)

/-- Saving for the ordinary ball density. -/
theorem ballNarrowRate (r : ℕ) (rp : 1 ≤ r) :
    (fun n => ballDensity r n - 1) =O[atTop]
      (fun n : ℕ => Real.log n ^ (-((narrowDegree r):ℝ)⁻¹)) :=
  narrowSaving rp (Or.inr rfl)

theorem radiusTwoDegree : narrowDegree 2 = 23 := by decide

end
end Astra.Hamming
