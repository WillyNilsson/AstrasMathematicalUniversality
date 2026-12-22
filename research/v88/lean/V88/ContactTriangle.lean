import V88.SharedAbc

/-! The three-point total bound, in the normalization of the
classification. This part takes place over ℚ with a+b=c>0. -/
namespace V88.Contact
open SixPoint Real
noncomputable section

def deficit (c n : ℕ) := 1 - rad n / ht c

def three (a b : ℕ) :=
  deficit (a+b) a + deficit (a+b) b + deficit (a+b) (a+b)

lemma positive {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : 0 < ht (a+b) :=
  log_pos (by exact_mod_cast (show 1 < a+b by omega))

theorem interval {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (le : c ≤ a+b) :
    0 ≤ deficit (a+b) c ∧ deficit (a+b) c ≤ 1 := by
  have p := positive ha hb
  exact ⟨sub_nonneg.mpr ((div_le_one p).mpr ((rad_le hc).trans (ht_mono hc le))),
    sub_le_self _ (div_nonneg (rad_nonneg c) p.le)⟩

theorem equation {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (co : Nat.Coprime a b) :
    three a b * ht (a+b) = 3*ht (a+b)-rad (A a b) := by
  have p := positive ha hb
  unfold three deficit A
  rw [rad_abc co]
  field_simp
  ring

def Two : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b →
    B ≤ ht (a+b) → three a b ≤ 2+ε

theorem budget_iff : Two ↔ ABC := by
  constructor
  · intro h ε he
    obtain ⟨B,hB⟩ := h ε he
    refine ⟨max B 0, fun a b ha hb co => ?_⟩
    have hc := positive ha hb
    rcases le_total B (ht (a+b)) with ha'|ha'
    · linarith [equation ha hb co,mul_le_mul_of_nonneg_right (hB a b ha hb co ha') hc.le,
        le_max_right B 0]
    linarith [mul_nonneg he.le hc.le,rad_nonneg (A a b),le_max_left B 0]
  intro h ε he
  obtain ⟨K,hK⟩ := h (ε/2) (by linarith)
  refine ⟨K/(ε/2), fun a b ha hb co ht' => ?_⟩
  have he' := (div_le_iff₀ (by linarith : 0 < ε/2)).mp ht'
  apply le_of_mul_le_mul_right _ (positive ha hb)
  linarith [equation ha hb co,hK a b ha hb co]

theorem budget_openai : Two ↔ OAI.NumberTheory.ABC.Conjecture :=
  budget_iff.trans (log_standard.symm.trans standard_iff_openai)

end
end V88.Contact
