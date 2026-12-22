import V88.SixEndpoint

/-! The exact conventional rational abc statement, and the same
multiplicative-factor convention as the fixed-size rank test. -/
namespace V88.SixPoint
open Real UniqueFactorizationMonoid
noncomputable section

def Standard : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a+b=c →
    c ≤ K * (radical (a*b*c) : ℕ) ^ (1+ε)

theorem log_standard : Standard ↔ ABC := by
  constructor
  · intro h ε he
    obtain ⟨K,hK⟩ := h ε he
    let L := max K 1
    have hl : 1 ≤ L := le_max_right _ _
    have hl' : 0 < L := by linarith
    refine ⟨log L,fun a b ha hb co => ?_⟩
    have hr : 0 < ((radical (a*b*(a+b)) : ℕ) : ℝ) :=
      by exact_mod_cast Nat.radical_pos _
    have hu := (hK a b (a+b) ha hb co rfl).trans
      (mul_le_mul_of_nonneg_right (show K ≤ L from le_max_left _ _) (by positivity))
    have hi := log_le_log (by positivity) hu
    rw [log_mul hl'.ne' (by positivity),log_rpow hr] at hi
    change ht (a+b) ≤ log L + (1+ε)*rad (A a b) at hi
    rcases le_total (ht (a+b)) (rad (A a b)) with h0|h0
    · linarith [log_nonneg hl,mul_nonneg he.le (ht_nonneg (by omega : 0 < a+b))]
    linarith [mul_le_mul_of_nonneg_left h0 he.le]
  intro h ε he
  let δ := ε/(1+ε)
  obtain ⟨K,hK⟩ := h δ (by unfold δ; positivity)
  refine ⟨exp ((1+ε)*K),fun a b c ha hb co e => ?_⟩
  subst c
  have hr : 0 < ((radical (a*b*(a+b)) : ℕ) : ℝ) :=
    by exact_mod_cast Nat.radical_pos _
  rw [← log_le_log_iff (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_exp,log_rpow hr]
  change ht (a+b) ≤ (1+ε)*K + (1+ε)*rad (A a b)
  have f := mul_le_mul_of_nonneg_left (hK a b ha hb co) (by linarith : 0 ≤ 1+ε)
  have g : (1+ε)*(1-δ)=1 := by unfold δ; field_simp; ring
  rw [← mul_assoc,g,one_mul] at f
  linarith

def Comparison (H : ℕ → ℕ → ℝ) (q : ℝ) :=
  ∃ C : ℝ, ∀ a b : ℕ, 0 < a → a < b → a.Coprime b → H a b ≤ C+q*total a b

def cutoff := 1/critical

theorem cutoff_pos : 0 < cutoff := one_div_pos.mpr (by linarith [critical_pos])

theorem compare_iff (H : ℕ → ℕ → ℝ) {q : ℝ} (hq : 0 < q) :
    Comparison H q ↔ At H (1/q) := by
  constructor
  · rintro ⟨C,h⟩
    refine ⟨C/q,fun a b ha lt co => ?_⟩
    rw [one_div,inv_mul_eq_div,add_div' _ _ _ hq.ne',div_le_div_iff_of_pos_right hq]
    linarith [h a b ha lt co]
  rintro ⟨C,h⟩
  refine ⟨C*q,fun a b ha lt co => ?_⟩
  have e := h a b ha lt co
  rw [one_div,inv_mul_eq_div,div_le_iff₀ hq] at e
  linarith

theorem cutoff_iff (H : ℕ → ℕ → ℝ) :
    (∀ q : ℝ, cutoff < q → Comparison H q) ↔ Threshold H := by
  constructor
  · intro h s hs lt
    have he := h (1/s) (one_div_lt_one_div_of_lt hs lt)
    rwa [compare_iff H (by positivity),one_div_one_div] at he
  intro h q hq
  have p := cutoff_pos.trans hq
  rw [compare_iff H p]
  exact h _ (by positivity) (by
    have e := one_div_lt_one_div_of_lt cutoff_pos hq
    simpa only [cutoff,one_div_one_div] using e)

theorem third_iff : (∀ q : ℝ, cutoff < q → Comparison focus q) ↔ Standard :=
  (cutoff_iff focus).trans (iff_third.trans log_standard.symm)

theorem highest_iff : (∀ q : ℝ, cutoff < q → Comparison highest q) ↔ Standard :=
  (cutoff_iff highest).trans (iff_max.trans log_standard.symm)

theorem sharp (h : Standard) {q : ℝ} (hq : 0 < q) :
    Comparison focus q ↔ cutoff < q := by
  refine ⟨fun u => ?_,fun lt => third_iff.mpr h _ lt⟩
  by_contra! e
  have hc := one_div_le_one_div_of_le hq e
  rw [cutoff,one_div_one_div] at hc
  exact no_larger hc ((compare_iff _ hq).mp u)

end
end V88.SixPoint
