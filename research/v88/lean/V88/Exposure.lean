import V88.Retention

/-! Positive weights exposing a single global geometric value.
This is the scalar part of the argument in expose.md. -/

noncomputable section

open Real

namespace V88.Exposure

def softBit (w x : ℝ) : ℝ := w * log (1 + exp (x / w))

def coin (w x : ℝ) : ℝ := 1 / (1 + exp (-x / w))

def loss (w t x : ℝ) : ℝ :=
  (1-coin w t)*softBit w x + coin w t*softBit w (-x)

def gap (w t x : ℝ) : ℝ := loss w t x - loss w t t

theorem coin_pos (w x : ℝ) : 0 < coin w x := by
  unfold coin
  positivity

theorem coin_compl (w x : ℝ) : 1 - coin w x = coin w (-x) := by
  unfold coin
  rw [neg_neg, neg_div, exp_neg]
  have h := exp_pos (x / w)
  field_simp
  ring

theorem coin_compl_pos (w x : ℝ) : 0 < 1 - coin w x :=
  (coin_compl w x).symm ▸ coin_pos w (-x)

theorem coin_inj {w : ℝ} (hw : 0 < w) : Function.Injective (coin w) := by
  intro x y he
  unfold coin at he
  simp only [one_div, inv_inj, add_right_inj, Real.exp_injective.eq_iff] at he
  exact neg_injective (div_left_inj₀ hw.ne' |>.mp he)

theorem loss_formula (w t x : ℝ) :
    loss w t x =
    -w * ((1-coin w t)*log (1-coin w x) + coin w t*log (coin w x)) := by
  rw [coin_compl w x]
  unfold loss coin softBit
  simp only [neg_neg, one_div, log_inv]
  ring

theorem strict_cross {p q : ℝ} (hp : 0 < p) (hpc : 0 < 1-p)
    (hq : 0 < q) (hqc : 0 < 1-q) (hne : q ≠ p) :
    (1-p)*log (1-q) + p*log q < (1-p)*log (1-p) + p*log p := by
  have ha := log_lt_sub_one_of_pos (div_pos hq hp)
    (show q / p ≠ 1 from fun he => hne ((div_eq_one_iff_eq hp.ne').mp he))
  have hb := log_le_sub_one_of_pos (div_pos hqc hpc)
  rw [log_div hq.ne' hp.ne'] at ha
  rw [log_div hqc.ne' hpc.ne'] at hb
  have ha' := mul_lt_mul_of_pos_left ha hp
  have hb' := mul_le_mul_of_nonneg_left hb hpc.le
  rw [mul_sub p (q/p), mul_div_cancel₀ _ hp.ne'] at ha'
  rw [mul_sub (1-p) ((1-q)/(1-p)), mul_div_cancel₀ _ hpc.ne'] at hb'
  linarith

theorem gap_pos {w t x : ℝ} (hw : 0 < w) (hne : x ≠ t) : 0 < gap w t x := by
  apply sub_pos.mpr
  rw [loss_formula, loss_formula]
  apply mul_lt_mul_of_neg_left _ (neg_neg_of_pos hw)
  exact strict_cross (coin_pos w t) (coin_compl_pos w t)
    (coin_pos w x) (coin_compl_pos w x) ((coin_inj hw).ne hne)

theorem gap_nonneg {w : ℝ} (hw : 0 < w) (t x : ℝ) : 0 ≤ gap w t x := by
  by_cases he : x = t
  · simp [he, gap]
  exact (gap_pos hw he).le

theorem gap_eq_zero {w t x : ℝ} (hw : 0 < w) : gap w t x = 0 ↔ x = t := by
  refine ⟨fun h => by_contra fun hne => (gap_pos hw hne).ne' h, ?_⟩
  rintro rfl
  simp [gap]

theorem gap_continuous (w t : ℝ) : Continuous (gap w t) := by
  unfold gap loss softBit
  fun_prop (disch := intro x; positivity)

end V88.Exposure
