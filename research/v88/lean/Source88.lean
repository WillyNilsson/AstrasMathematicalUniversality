import Theorems.Abc
import V88.SharedAbc
import Lean

/-! The fixed-size equivalence itself is independent of either source
abc theorem. Here we separately specialize its forward direction
using the pinned AAC proof. -/
namespace V88.FromAAC
open SixPoint

theorem standard : Standard := fun _ h => Theorems.abc h

theorem threshold {q : ℝ} (hq : 0 < q) :
    Test q ↔ cutoff < q := test_sharp standard hq

theorem rank_test {q : ℝ} (hq : cutoff < q) :
    ∃ C : ℝ, ∀ a b : ℕ, 0 < a → a < b → a.Coprime b →
      ht (reading a b Grouping.third).det.natAbs/4 ≤ C + q*measured a b :=
  fixed_size.mpr standard q hq

/-- Route through all of the rank estimates, then back by the
second cover, to the actual statement in the pinned OpenAI module. -/
theorem openai_via_cuts : OAI.NumberTheory.ABC.Conjecture :=
  openai_fixed.mp fun _ h => rank_test h

end V88.FromAAC

#check V88.FromAAC.rank_test
#print axioms V88.FromAAC.threshold
#print axioms V88.FromAAC.rank_test
#print axioms V88.FromAAC.openai_via_cuts

open Lean Elab Command in
set_option maxHeartbeats 20000000 in
run_cmd do
  for root in #[`V88.FromAAC.standard, `V88.FromAAC.threshold, `V88.FromAAC.rank_test,
      `V88.FromAAC.openai_via_cuts] do
    for ax in ← Lean.collectAxioms root do
      unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
        throwError m!"Disallowed {ax} in {root}"
    logInfo m!"Checked {root}"
