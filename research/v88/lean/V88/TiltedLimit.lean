import V88.Rays
import V88.BlockSum

/-! The limiting inequality for every alphabet from finite type tests.
The first argument of F is the number of auxiliary vertical slots.
The second is a signed distance along the chosen ray. -/

noncomputable section
open Real Set Filter Topology

namespace V88.Fusion

def centered (r : ℕ → ℝ) (F : ℕ → ℝ → ℝ) (m : ℕ) (R : ℝ) :=
  F m R - 2*R * log (r m)

theorem one_block {d : ℝ} (hd : 2 ≤ d) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (dim : ∀ i, r i + r (i+2) = d * r (i+1)) (F : ℕ → ℝ → ℝ)
    (m : ℕ) {R ε : ℝ} (hR : 0 < R)
    (test : words (2*R) (F m R) (F (m+2) R) (F (m+1) R + 2*R*log d + ε)) :
    r m * centered r F m R + r (m+2) * centered r F (m+2) R ≤
    d * r (m+1) * (centered r F (m+1) R + ε) := by
  have hw := weighted (by positivity) (hr m) (hr (m+2)) test
  rw [dim, log_mul (show d ≠ 0 by linarith) (hr _).ne'] at hw
  unfold centered
  linarith

theorem limiting {d A c P Y : ℝ} (hd : 2 ≤ d) (r : ℕ → ℝ) (hr : ∀ i, 0 < r i)
    (h0 : r 0 = 1) (h1 : r 1 = d) (dim : ∀ i, r i + r (i+2) = d * r (i+1))
    (F : ℕ → ℝ → ℝ)
    (base : ∀ R, F 0 R = A) (move : ∀ m, Antitone (centered r F m))
    {lower upper : ℝ → ℝ} (hl : Tendsto lower atTop (𝓝 c))
    (hu : Tendsto upper atTop (𝓝 (P-Y)))
    (cut : ∀ m, ∀ᶠ R in atTop, lower R ≤ centered r F m R)
    (back : ∀ᶠ R in atTop, centered r F 1 R ≤ upper R)
    (blocks : ∀ m, ∃ ε : ℝ → ℝ, Tendsto ε atTop (𝓝 0) ∧
        ∀ᶠ R in atTop, words (2*R) (F m R) (F (m+2) R) (F (m+1) R + 2*R*log d + ε R)) :
    share d * A + (1-share d)*c + Y ≤ P := by
  let e (m : ℕ) := ⨅ R, centered r F m R
  have bound (m : ℕ) (R : ℝ) : c ≤ centered r F m R := by
    apply le_of_tendsto hl
    filter_upwards [cut m, eventually_ge_atTop R] with S hs h
    exact hs.trans (move m h)
  have he (m : ℕ) : Tendsto (centered r F m) atTop (𝓝 (e m)) := by
    apply tendsto_atTop_ciInf (move m)
    refine ⟨c,?_⟩
    rintro _ ⟨R,rfl⟩
    exact bound m R
  have he0 : e 0 = A := by
    refine tendsto_nhds_unique (he 0) ?_
    have h : centered r F 0 = fun _ => A := by funext R; simp [centered, h0, base]
    rw [h]
    exact tendsto_const_nhds
  have hc (m : ℕ) : c ≤ e m := le_of_tendsto_of_tendsto hl (he m) (cut m)
  have hb (m : ℕ) : r m*e m + r (m+2)*e (m+2) ≤ d * r (m+1) * e (m+1) := by
    obtain ⟨ε,hε,hw⟩ := blocks m
    have h := le_of_tendsto_of_tendsto
      (((he m).const_mul (r m)).add ((he (m+2)).const_mul (r (m+2))))
      (((he (m+1)).add hε).const_mul (d * r (m+1)))
    rw [add_zero] at h
    apply h
    filter_upwards [hw, eventually_gt_atTop 0] with R ht hp
    exact one_block hd r hr dim F m hp ht
  have gain := projection_gain hd r e h0 h1 (fun i => (hr i).le) dim hc hb
  rw [he0] at gain
  linarith [le_of_tendsto_of_tendsto (he 1) hu back]

end V88.Fusion
