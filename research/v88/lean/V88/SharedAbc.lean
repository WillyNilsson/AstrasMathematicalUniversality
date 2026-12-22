import V88.FourTest
import OAI.NumberTheory.ABC.Basic

/-! No proof of abc is imported here. This conclusion uses
the unmodified OpenAI statement and the AAC convention for radicals. -/
namespace V88.SixPoint
noncomputable section

theorem same_radical (n : ℕ) :
    OAI.NumberTheory.ABC.radical n = (UniqueFactorizationMonoid.radical n : ℕ) := by
  rw [Nat.radical_eq_prod_primeFactors]
  rfl

theorem standard_iff_openai : Standard ↔ OAI.NumberTheory.ABC.Conjecture := by
  constructor
  · intro εh ε he
    obtain ⟨K,h⟩ := εh ε he
    refine ⟨max K 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun a b c ha hb _ add co => ?_⟩
    rw [same_radical]
    exact (h a b c ha hb co add).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro g ε he
    obtain ⟨K,_,h⟩ := g ε he
    refine ⟨K,fun a b c ha hb co add => ?_⟩
    rw [← same_radical]
    exact h a b c ha hb (by omega) add co

theorem openai_fixed :
    (∀ q : ℝ, cutoff < q → Test q) ↔ OAI.NumberTheory.ABC.Conjecture :=
  fixed_size.trans standard_iff_openai

theorem openai_sharp (h : OAI.NumberTheory.ABC.Conjecture) {q : ℝ} (hq : 0 < q) :
    Test q ↔ cutoff < q := test_sharp (standard_iff_openai.mpr h) hq

end
end V88.SixPoint
