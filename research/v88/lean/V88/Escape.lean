import V88.FarTerminals

/-! The transfer inequality in arbitrary vertical dimension. -/

open Real

noncomputable section

namespace V88.Fusion

def root (d : ℝ) : ℝ := (d - √(d^2-4))/2

def share (d : ℝ) : ℝ := root d / d

theorem root_laws {d : ℝ} (hd : 2 ≤ d) :
    0 < root d ∧ root d ≤ 1 ∧ root d * (d - root d) = 1 := by
  have hn : 0 ≤ d^2-4 := by nlinarith
  have he := Real.sq_sqrt hn
  have ha := Real.sqrt_nonneg (d^2-4)
  have hl : d-2 ≤ √(d^2-4) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hu : √(d^2-4) < d := by nlinarith
  unfold root
  exact ⟨by linarith, by linarith, by nlinarith⟩

theorem share_laws {d : ℝ} (hd : 2 ≤ d) : 0 < share d ∧ share d ≤ 1/2 := by
  obtain ⟨hr,hu,-⟩ := root_laws hd
  have hp : 0 < d := by linarith
  exact ⟨div_pos hr hp,(div_le_iff₀ hp).mpr (by linarith)⟩

theorem escape {d : ℝ} (hd : 2 ≤ d) {h : ℕ → ℝ} (hn : ∀ i, 0 ≤ h i)
    (hc : ∀ i, h i + h (i+2) ≤ d * h (i+1)) :
    root d * h 0 ≤ h 1 := by
  obtain ⟨-,hu,he⟩ := root_laws hd
  by_contra! hbad
  let u := fun i : ℕ => h (i+1) - root d * h i
  have hn' : u 0 < 0 := sub_neg.mpr hbad
  have hb (i : ℕ) : u i ≤ u 0 := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have hw : u (i+1) ≤ (d-root d) * u i := by
        unfold u
        linarith [hc i, congrArg (· * h i) he]
      have hneg := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ d - root d - 1 by linarith)
        (show u i ≤ 0 by linarith)
      linarith
  have hlin (i : ℕ) : h i ≤ h 0 + (i:ℝ)*u 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Nat.cast_succ]
      have hv : h (i+1) - root d * h i ≤ u 0 := hb i
      linarith [mul_le_of_le_one_left (hn i) hu]
  obtain ⟨n,hg⟩ := exists_nat_gt (h 0 / (-u 0))
  linarith [(div_lt_iff₀ (neg_pos.mpr hn')).mp hg,hlin n,hn n]

/-- Subtract the tilted matrix cut c, then weight by each vertical dimension. -/
theorem projection_gain {d c : ℝ} (hd : 2 ≤ d) (r e : ℕ → ℝ)
    (h0 : r 0 = 1) (h1 : r 1 = d) (hr : ∀ i, 0 ≤ r i)
    (dim : ∀ i, r i + r (i+2) = d * r (i+1))
    (low : ∀ i, c ≤ e i)
    (block : ∀ i, r i * e i + r (i+2)*e (i+2) ≤ d * r (i+1) * e (i+1)) :
    share d * e 0 + (1-share d)*c ≤ e 1 := by
  let a := fun i => r i * (e i - c)
  have ha (i : ℕ) : 0 ≤ a i := mul_nonneg (hr i) (sub_nonneg.mpr (low i))
  have hb (i : ℕ) : a i + a (i+2) ≤ d * a (i+1) := by
    unfold a
    linarith [block i, congrArg (· * c) (dim i)]
  have he := escape hd ha hb
  simp only [a,h0,h1,one_mul] at he
  have hp : 0 < d := by linarith
  unfold share
  field_simp
  linarith

end V88.Fusion
