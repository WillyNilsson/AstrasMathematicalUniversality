import V88.SixWide

/-! The exact threshold for the three regroupings at size four.
Use a slope multiplying the determinant height so the critical
constant is 1 + 3τ. The coefficient on the total loss is its reciprocal. -/
namespace V88.SixPoint
noncomputable section

def focus (a b : ℕ) := height (a+b) (b-a)
def highest (a b : ℕ) := max (max (height a (a+2*b)) (height b (2*a+b))) (focus a b)
def critical := 1 + 3*τ
theorem critical_pos : 1 < critical := by unfold critical; linarith [τ_pos]

def At (H : ℕ → ℕ → ℝ) (s : ℝ) :=
  ∃ C : ℝ, ∀ a b : ℕ, 0 < a → a < b → a.Coprime b → s*H a b ≤ total a b + C

def Threshold (H : ℕ → ℕ → ℝ) := ∀ s : ℝ, 0 < s → s < critical → At H s

theorem upper_height {a b : ℕ} (ha : 0 < a) (lt : a < b) :
    highest a b ≤ ht (a+b)+ht 2 := by
  have hc : 0 < a+b := by omega
  have aux {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (le : x ≤ a+b) (ly : y ≤ 2*(a+b)) :
      height x y ≤ ht (a+b)+ht 2 := by
    have e := ht_mono hy ly
    rw [ht_mul (by decide) hc] at e
    rw [height_eq hx hy]
    linarith [ht_nonneg (by decide : 0 < 2),ht_mono hx le]
  unfold highest focus
  exact max_le (max_le (aux ha (by omega) (by omega) (by omega))
    (aux (by omega) (by omega) (by omega) (by omega)))
    (aux hc (by omega) (by omega) (by omega))

theorem lower_height {a b : ℕ} (ha : 0 < a) (lt : a < b)
    (wide : a+b ≤ 2*(b-a)) :
    ht (a+b) ≤ focus a b + ht 2 := by
  have hd : 0 < b-a := by omega
  have hc : 0 < a+b := by omega
  have e := ht_mono hc wide
  rw [ht_mul (by decide) hd] at e
  rw [focus,height_eq hc hd]
  linarith [ht_nonneg (by decide : 0 < 2)]

theorem forward (h : ABC) : Threshold highest := by
  intro s hs ht'
  let ε := min 1 ((critical-s)/6)
  have he : 0 < ε := lt_min zero_lt_one (by linarith)
  have h1 : ε ≤ 1 := min_le_left _ _
  have h2 : s ≤ critical - 6*ε := by
    have : ε ≤ (critical-s)/6 := min_le_right _ _
    linarith
  obtain ⟨K,hK⟩ := h ε he
  refine ⟨s*ht 2 + 3*τ*ht 2 + K + τ*(ht 27+ht 4+ht 216),fun a b ha lt co => ?_⟩
  have hb : 0 < b := by omega
  have t := ht_nonneg (by omega : 0 < a+b)
  have g : s ≤ (1-τ)*(1-ε)+τ*(4-6*ε) := by
    unfold critical at h2
    nlinarith [mul_nonneg he.le (sub_nonneg.mpr τ_lt.le)]
  linarith only [mul_le_mul_of_nonneg_right g t,
    mul_le_mul_of_nonneg_left (hK _ _ ha hb co) (sub_nonneg.mpr τ_lt.le),
    mul_le_mul_of_nonneg_left (six_estimate he.le h1 hK ha lt co) τ_pos.le,
    (total_bounds ha lt co).1,mul_le_mul_of_nonneg_left (upper_height ha lt) hs.le]

theorem weaker {s : ℝ} (hs : 0 ≤ s) (h : At highest s) : At focus s := by
  obtain ⟨C,h⟩ := h
  exact ⟨C, fun a b ha lt co => le_trans
    (mul_le_mul_of_nonneg_left (le_max_right _ _) hs) (h _ _ ha lt co)⟩

theorem wide_of_at {δ : ℝ} (hd : δ ≤ 1) (h : At focus (critical-δ)) :
    ∃ C, WideAt δ C := by
  obtain ⟨C,h⟩ := h
  have h1 : 0 ≤ critical-δ := by linarith [critical_pos]
  refine ⟨C + 2*τ*ht 2 + (critical-δ)*ht 2,fun a b ha lt co wide => ?_⟩
  have hh := h a b ha lt co
  have he := mul_le_mul_of_nonneg_left (lower_height ha lt wide) h1
  unfold critical at he hh ⊢
  linarith only [he,hh,(total_bounds ha lt co).2]

theorem converse (h : Threshold focus) : ABC := by
  intro ε he
  let δ := min 1 (ε/2)
  have hd : 0 < δ := lt_min zero_lt_one (by linarith)
  have hl : δ ≤ 1 := min_le_left _ _
  have hm : δ ≤ ε/2 := min_le_right _ _
  obtain ⟨C,hc⟩ := wide_of_at hl (h (critical-δ) (by linarith [critical_pos]) (by linarith))
  obtain ⟨K,hk⟩ := extend_all hd.le hl hc
  refine ⟨K,fun a b ha hb co => ?_⟩
  exact (mul_le_mul_of_nonneg_right (by linarith : 1-ε ≤ 1-2*δ)
    (ht_nonneg (by omega : 0 < a+b))).trans (hk _ _ ha hb co)

theorem iff_third : Threshold focus ↔ ABC :=
  ⟨converse,fun h s hs lt => weaker hs.le (forward h s hs lt)⟩

theorem iff_max : Threshold highest ↔ ABC :=
  ⟨fun h => converse fun s hs lt => weaker hs.le (h s hs lt),forward⟩

end
end V88.SixPoint
