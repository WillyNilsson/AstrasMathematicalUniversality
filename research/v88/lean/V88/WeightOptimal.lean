import V88.WeightCompact

/-! Exact simultaneous cut at a fixed expression, including optimization
over an entire compact family. -/
namespace V88.Stable
open V88.Stable.Tree Topology
noncomputable section

variable {ι Ω : Type*} [TopologicalSpace Ω]
  {d : Ω → ℝ → ι → ℝ} {t : Tree ι}

theorem branch_continuous (f : ι → ℝ) (ok : smooth t)
    (cont : ∀ i r, 0 < r → Continuous (fun p => d p r i)) {r : ℝ} (pr : 0 < r) :
    Continuous (fun p => branch f t (d p) r) := by
  have v : Continuous (fun p => val (shift f (d p r) r) t) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have e (i) : Continuous (fun a => shift f (d a r) r i) :=
      continuous_const.sub ((cont i r pr).div_const r)
    exact (limits (g := fun a => shift f (d a r) r) (f := shift f (d p r) r)
      (fun i => (e i).continuousAt) f ok).1
  exact continuous_const.mul (continuous_const.sub v)

variable [CompactSpace Ω]

theorem optimize (f : ι → ℝ) (ok : smooth t)
    (inc : ∀ p i, Rising (fun r => d p r i))
    (cont : ∀ i r, 0 < r → Continuous (fun p => d p r i)) (C : ℝ) :
    Achievable (fun p => branch f t (d p)) C ↔
      ∃ p, Below (weighted f t (d p)) C := by
  have e := choose (g := fun p => branch f t (d p))
    (fun p => branch_rising f t (inc p)) (fun _ pr => branch_continuous f ok cont pr) C
  exact e.trans (exists_congr fun p => exact_cut f ok (inc p) C)

end
end V88.Stable
