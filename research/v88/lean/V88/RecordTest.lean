import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! No product inequality is assumed. The partial margins may be
unbounded below. This is the decoding step after the stack bound. -/

namespace V88.Records

open Filter Topology

variable (A O e : ℕ → ℝ) (d : ℝ)
  (eq : ∀ n : ℕ, O n + (n+1:ℝ)*d = A n + e n)
  (nonneg : ∀ n, 0 ≤ e n) (small : Tendsto e atTop (𝓝 0)) (mono : Antitone A)

include eq nonneg small mono

theorem lower_test (t : ℝ) :
    (∀ n, t ≤ A n) ↔ (∀ n : ℕ, t ≤ O n + (n+1:ℝ)*d) := by
  constructor
  · intro h n
    rw [eq]
    exact (h n).trans (le_add_of_nonneg_right (nonneg n))
  intro h n
  apply ge_of_tendsto (show Tendsto (fun m => A n + e m) atTop (𝓝 (A n)) from by
    simpa using (tendsto_const_nhds (x := A n)).add small)
  filter_upwards [eventually_ge_atTop n] with m hm
  have hb := h m
  rw [eq] at hb
  exact hb.trans (add_le_add_left (mono hm) _)

omit nonneg in
theorem breakdown {n : ℕ} (h : A n < 0) :
    ∀ᶠ m : ℕ in atTop, O m+(m+1:ℝ)*d < 0 := by
  have he := small.eventually (gt_mem_nhds (neg_pos.mpr h))
  filter_upwards [he, eventually_ge_atTop n] with m hm hnm
  rw [eq]
  linarith [mono hnm]

omit nonneg mono in
theorem recover {a : ℝ} (lim : Tendsto A atTop (𝓝 a)) :
    Tendsto (fun m : ℕ => O m + (m+1:ℝ)*d) atTop (𝓝 a) := by
  simp_rw [eq]
  simpa using lim.add small

omit nonneg mono in
theorem intercept {a : ℝ} (lim : Tendsto A atTop (𝓝 a)) :
    Tendsto (fun m : ℕ => 2 * O m - O (2*m+1)) atTop (𝓝 a) := by
  have h := recover A O e d eq small lim
  have hm : Tendsto (fun m : ℕ => 2*m+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => by dsimp; omega) tendsto_id
  have hh := (h.const_mul 2).sub (h.comp hm)
  rw [show (2:ℝ)*a-a=a by ring] at hh
  refine hh.congr' (Eventually.of_forall fun m => ?_)
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  ring

end V88.Records
