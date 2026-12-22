import V88.RecordFamily
import Mathlib.Analysis.SpecificLimits.Basic

/-! Compact selection with non-monotone observations. Penalize the
first j calibration conditions and hold j fixed before increasing n. -/
namespace V88.Binary
open Set Finset Filter Topology

variable {X : Type*} [TopologicalSpace X] {K : Set X} (hk : IsCompact K)
  (f : X → ℝ) (d R : ℕ → X → ℝ)

def fee (f : X → ℝ) (d : ℕ → X → ℝ) (j : ℕ) (x : X) := f x + j*d j x

omit [TopologicalSpace X] in
theorem fee_mono (x : X) (nn : ∀ i, 0 ≤ d i x) (inc : Monotone fun i => d i x) :
    Monotone fun i => fee f d i x := by
  intro i j h
  exact add_le_add le_rfl (mul_le_mul (by exact_mod_cast h) (inc h) (nn _) (Nat.cast_nonneg _))

include hk in
theorem compact (hf : Continuous f) (hd : ∀ j, Continuous (d j))
    (nn : ∀ x ∈ K, ∀ j, 0 ≤ d j x) (inc : ∀ x ∈ K, Monotone fun i => d i x)
    (below : ∀ j : ℕ, ∀ s : ℝ, 0 < s → s < 1 →
      ∀ᶠ n in atTop, ∀ x ∈ K, s*fee f d j x ≤ R n x)
    (above : ∀ x ∈ K, (∀ j, d j x = 0) → ∀ n, R n x ≤ f x)
    (C : ℝ) :
    (∃ᶠ n in atTop, ∃ x ∈ K, R n x ≤ C) ↔
      ∃ x ∈ K, f x ≤ C ∧ ∀ j, d j x = 0 := by
  constructor
  · intro test
    obtain ⟨_,x,hx,_⟩ := test.exists
    have hc (j) : Continuous (fee f d j) := hf.add (continuous_const.mul (hd j))
    let Z (j) := {y | fee f d j y ≤ C}
    have closed (j) : IsClosed (Z j) := isClosed_le (hc j) continuous_const
    have level (j) : ∃ y ∈ K, fee f d j y ≤ C := by
      obtain ⟨y,hy,minim⟩ := hk.exists_isMinOn ⟨x,hx⟩ (hc j).continuousOn
      refine ⟨y,hy,?_⟩
      have b (s : ℝ) (hs : 0 < s) (lt : s < 1) : s*fee f d j y ≤ C := by
        obtain ⟨n,⟨z,hz,hzc⟩,lo⟩ := (test.and_eventually (below j s hs lt)).exists
        exact (mul_le_mul_of_nonneg_left (minim hz) hs.le).trans ((lo z hz).trans hzc)
      by_contra! h
      by_cases pos : 0 < fee f d j y
      · obtain ⟨s,hs,ls⟩ := exists_between (show max 0 (C/fee f d j y) < 1 from
          max_lt zero_lt_one ((div_lt_iff₀ pos).mpr (by linarith)))
        exact ((div_lt_iff₀ pos).mp (lt_of_le_of_lt (le_max_right _ _) hs)).not_ge
          (b s (lt_of_le_of_lt (le_max_left _ _) hs) ls)
      have := b (1/2) (by norm_num) (by norm_num)
      linarith
    have fin (s : Finset ℕ) : (K ∩ ⋂ i ∈ s, Z i).Nonempty := by
      obtain ⟨y,hy,p⟩ := level (s.sup id)
      refine ⟨y,hy,mem_iInter₂.mpr fun i hi => ?_⟩
      exact (fee_mono f d y (nn y hy) (inc y hy) (Finset.le_sup (f := id) hi)).trans p
    obtain ⟨y,hy,hz⟩ := hk.inter_iInter_nonempty Z closed fin
    have k (j) : f y+j*d j y ≤ C := mem_iInter.mp hz j
    refine ⟨y,hy,by simpa using k 0,?_⟩
    intro j
    apply le_antisymm _ (nn y hy j)
    by_contra! hp
    obtain ⟨n,hn⟩ := exists_nat_gt ((C-f y)/d j y)
    have h := mul_le_mul (show (n:ℝ) ≤ (↑(max n j):ℝ) by exact_mod_cast le_max_left n j)
      (inc y hy (le_max_right n j)) hp.le (Nat.cast_nonneg _)
    change (n:ℝ)*d j y ≤ (↑(max n j):ℝ)*d (max n j) y at h
    linarith [(div_lt_iff₀ hp).mp hn,k (max n j)]
  rintro ⟨x,hx,e,z⟩
  exact (Eventually.of_forall (fun n => ⟨x,hx,(above x hx z n).trans e⟩)).frequently

end V88.Binary
