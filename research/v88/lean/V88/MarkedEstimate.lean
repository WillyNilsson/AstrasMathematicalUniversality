import V88.MarkedProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Equivalent quantifiers, including the same additive constant under
exponentiation, for the scalar limits and the usual rational abc bound.
There is no use of an abc theorem here. -/
namespace V88.Mark
open Finset Real Filter Topology UniqueFactorizationMonoid
noncomputable section

def bound (q C : ℝ) :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a+b=c →
    c ≤ exp C * ((radical (a*b*c) : ℕ) : ℝ) ^ q

def scales (q C : ℝ) :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a+b=c →
    ∃ h r : ℝ, Tendsto (level c) atTop (𝓝 h) ∧
      Tendsto (combined a b c) (𝓝[>] 0) (𝓝 r) ∧ h ≤ C + q*r

theorem scales_iff (q C : ℝ) : scales q C ↔ bound q C := by
  unfold scales bound
  apply forall_congr' ; intro a
  apply forall_congr' ; intro b
  apply forall_congr' ; intro c
  apply forall_congr' ; intro ha
  apply forall_congr' ; intro hb
  apply forall_congr' ; intro co
  apply forall_congr' ; intro add
  have hc : 0 < (c:ℝ) := by exact_mod_cast (show 0 < c by omega)
  have hr : 0 < ((radical (a*b*c) : ℕ) : ℝ) := by
    exact_mod_cast Nat.radical_pos (a*b*c)
  rw [compare_iff ha hb co add, Real.log_le_iff_le_exp hc, Real.exp_add,
    Real.rpow_def_of_pos hr, mul_comm q]

end
end V88.Mark
