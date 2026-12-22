import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Maps.Proper.Basic

/-! Integer product tests suffice in the compact convex selection problem. -/

noncomputable section

open Set Filter Topology

namespace V88.Selection

variable {I : Type*} [Fintype I] {K : Set (I → ℝ)}

/-- Extend integer multiplicities to nonnegative real weights. The vector
witness may vary freely with those multiplicities. -/
theorem real_weights (hk : IsCompact K)
    (test : ∀ k : I → ℕ, ∃ x ∈ K, 0 ≤ ∑ i, (k i : ℝ) * x i)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) :
    ∃ x ∈ K, 0 ≤ ∑ i, w i * x i := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let S : Set ((I → ℝ) × K) := {z | 0 ≤ ∑ i, z.1 i * (z.2 : I → ℝ) i}
  have closed : IsClosed S := by
    refine isClosed_le continuous_const (continuous_finsetSum _ fun i _ => ?_)
    exact ((continuous_apply i).comp continuous_fst).mul
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))
  let a (r : ℝ) (i : I) := (⌊w i * r⌋₊ : ℝ) / r
  have ht : Tendsto a atTop (𝓝 w) :=
    tendsto_pi_nhds.mpr fun i => tendsto_nat_floor_mul_div_atTop (hw i)
  have he : ∀ᶠ r : ℝ in atTop, a r ∈ Prod.fst '' S := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    obtain ⟨x, hx, hx'⟩ := test (fun i => ⌊w i * r⌋₊)
    refine ⟨(a r,⟨x,hx⟩), ?_, rfl⟩
    change 0 ≤ ∑ i, ((⌊w i * r⌋₊ : ℝ) / r) * x i
    simp only [div_eq_mul_inv, mul_right_comm _ r⁻¹, ← Finset.sum_mul]
    exact mul_nonneg hx' (inv_pos.mpr hr).le
  obtain ⟨⟨u,x⟩, hx, hu⟩ :=
    (isClosedMap_fst_of_compactSpace S closed).mem_of_tendsto ht he
  change u = w at hu
  subst u
  exact ⟨x, x.property, hx⟩

theorem orthant (hc : Convex ℝ K) (hk : IsCompact K)
    (test : ∀ k : I → ℕ, ∃ x ∈ K, 0 ≤ ∑ i, (k i : ℝ) * x i) :
    ∃ x ∈ K, ∀ i, 0 ≤ x i := by
  classical
  by_contra hn
  have hd : Disjoint K (Ici (0 : I → ℝ)) :=
    disjoint_left.mpr fun x hx hx' => hn ⟨x,hx,hx'⟩
  obtain ⟨f,u,v,ha,hu,hb⟩ := geometric_hahn_banach_compact_closed hc hk
    (convex_Ici 0) isClosed_Ici hd
  have hv : v < 0 := by simpa using hb 0 self_mem_Ici
  let e (i : I) : I → ℝ := Pi.single i 1
  have hf (i : I) : 0 ≤ f (e i) := by
    by_contra! h
    let r := v / f (e i)
    have hr : 0 ≤ r := (div_pos_of_neg_of_neg hv h).le
    have he : r • e i ∈ Ici (0 : I → ℝ) := by
      have hei : 0 ≤ e i := by
        intro j
        by_cases hj : j = i <;> simp [e, hj]
      exact smul_nonneg hr hei
    have h' := hb _ he
    rw [map_smul, smul_eq_mul, show r = v / f (e i) from rfl, div_mul_cancel₀ _ h.ne] at h'
    exact (lt_irrefl _ h')
  obtain ⟨x,hx,hx'⟩ := real_weights hk test (fun i => f (e i)) hf
  have he : (∑ i, x i • e i) = x := by
    simp only [e, ← Pi.single_smul', smul_eq_mul, mul_one, Finset.univ_sum_single]
  have hfx : 0 ≤ f x := by
    rw [← he, map_sum]
    simpa only [map_smul, smul_eq_mul, mul_comm] using hx'
  exact hfx.not_gt ((ha _ hx).trans (hu.trans hv))

end V88.Selection
