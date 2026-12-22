import V88.SixSlope

/-! The limiting coefficient itself fails. The obstruction uses
nothing beyond powers of three and the two elementary height bounds. -/
namespace V88.SixPoint
open Real
noncomputable section

theorem sequence (n : ℕ) :
    ∃ t : ℕ, 0 < t ∧ 3^(2^n) = 1+2^(n+1)*t := by
  induction n with
  | zero => exact ⟨1,by decide,by decide⟩
  | succ n ih =>
    obtain ⟨t,ht,he⟩ := ih
    refine ⟨t+2^n*t^2,by positivity,?_⟩
    rw [pow_succ 2 n,pow_mul,he]
    ring

theorem no_unit (K : ℝ) :
    ¬ ∀ a b : ℕ, 0 < a → 0 < b → a.Coprime b → ht (a+b) ≤ rad (A a b) + K := by
  intro h
  have p : 0 < ht 2 := log_pos (by norm_num)
  obtain ⟨n,hn⟩ := exists_nat_gt ((K+ht 3)/ht 2)
  have he := (div_lt_iff₀ p).mp hn
  obtain ⟨t,ht',e⟩ := sequence n
  let b := 2^(n+1)*t
  have hb : 0 < b := by unfold b; positivity
  have hc : 1+b = 3^(2^n) := e.symm
  have hh := h 1 b (by decide) hb (by simp)
  have hu : rad (A 1 b) ≤ ht 2 + ht t + ht 3 := by
    rw [A,one_mul,hc]
    apply (rad_mul _ _).trans
    apply add_le_add
    · apply (rad_mul _ _).trans
      rw [rad_pow _ (by omega : 0 < n+1)]
      exact add_le_add (rad_le (by decide)) (rad_le ht')
    rw [rad_pow _ (by positivity : 0 < (2:ℕ)^n)]
    exact rad_le (by decide)
  have hl := ht_mono hb (show b ≤ 1+b by omega)
  have hq : ht b = ((n:ℝ)+1)*ht 2+ht t := by
    rw [show b = 2^(n+1)*t from rfl,ht_mul (by positivity) ht',ht_pow,
      Nat.cast_add,Nat.cast_one]
  linarith

theorem no_endpoint : ¬ At focus critical := by
  intro h
  obtain ⟨C,hc⟩ := wide_of_at (show (0:ℝ) ≤ 1 by norm_num) (by simpa using h)
  obtain ⟨K,hk⟩ := extend_all (by norm_num) (by norm_num) hc
  exact no_unit K (by simpa using hk)

theorem no_larger {s : ℝ} (h : critical ≤ s) : ¬ At focus s := by
  rintro ⟨C,hc⟩
  apply no_endpoint
  refine ⟨C, fun a b ha lt co => ?_⟩
  have he : 0 ≤ focus a b := by
    rw [focus,height_eq (by omega) (by omega)]
    have := ht_nonneg (by omega : 0 < a+b)
    have := ht_nonneg (by omega : 0 < b-a)
    positivity
  exact (mul_le_mul_of_nonneg_right h he).trans (hc _ _ ha lt co)

theorem no_larger_max {s : ℝ} (h : critical ≤ s) : ¬ At highest s :=
  fun e => no_larger h (weaker (by linarith [critical_pos]) e)

end
end V88.SixPoint
