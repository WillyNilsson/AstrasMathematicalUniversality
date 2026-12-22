import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! Any nonnegative concave loss starting at zero is nondecreasing. Its
slope at zero decides strictness at every positive resolution. -/

namespace V88.Hyperbolic

open Filter Set Topology

variable (L : ℝ → ℝ)
  (nn : ∀ t, 0 ≤ t → 0 ≤ L t)
  (bend : ∀ s t u, 0 ≤ s → s ≤ t → t ≤ u →
    (u-t)*L s + (t-s)*L u ≤ (u-s)*L t)

include nn bend in
theorem loss_mono : MonotoneOn L (Ici 0) := by
  intro s hs t ht hst
  by_contra! h
  let d := ((t-s)*L t+1)/(L s-L t)
  have he : d * (L s-L t) = (t-s)*L t + 1 := div_mul_cancel₀ _ (sub_pos.mpr h).ne'
  have hd : 0 < d := div_pos (by nlinarith [mul_nonneg (sub_nonneg.mpr hst) (nn t ht)])
    (sub_pos.mpr h)
  have hu := le_add_of_nonneg_right (a := t) hd.le
  have hh := bend s t (t+d) hs hst hu
  nlinarith [mul_nonneg (sub_nonneg.mpr hst) (nn (t+d) (le_trans ht hu))]

include bend in
theorem upper_slope {a : ℝ} (hz : L 0 = 0)
    (lim : Tendsto (fun u => L u / u) (𝓝[>] 0) (𝓝 a))
    {t : ℝ} (ht : 0 < t) : L t ≤ a*t := by
  apply (div_le_iff₀ ht).mp
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)]
    with s hs hst
  have hs' : 0 < s := hs
  have hst' : s < t := hst
  have hb := bend 0 s t le_rfl hs'.le hst'.le
  rw [hz] at hb
  apply (div_le_div_iff₀ ht hs').mpr
  linarith

include nn bend in
theorem loss_iff {a : ℝ} (hz : L 0 = 0)
    (lim : Tendsto (fun u => L u / u) (𝓝[>] 0) (𝓝 a))
    {t : ℝ} (ht : 0 < t) : 0 < L t ↔ 0 < a := by
  constructor
  · intro hp
    have hu := upper_slope L bend hz lim ht
    by_contra! hn
    linarith [mul_nonpos_of_nonpos_of_nonneg hn ht.le]
  intro hp
  have h : ∀ᶠ s in 𝓝[>] (0:ℝ), 0 < L s / s ∧ 0 < s ∧ s < t :=
    (lim.eventually (lt_mem_nhds hp)).and
      (Filter.Eventually.and self_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)))
  obtain ⟨s,hp',hs,hst⟩ := h.exists
  have hl := (lt_div_iff₀ hs).mp hp'
  rw [zero_mul] at hl
  exact hl.trans_le (loss_mono L nn bend hs.le ht.le hst.le)

end V88.Hyperbolic
