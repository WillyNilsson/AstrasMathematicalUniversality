import V88.WeightSlope

/-! Equality of upper cuts also covers the case of infinite loss. -/
namespace V88.Stable
open Filter Topology V88.Stable.Tree
noncomputable section

def Below (g : ℝ → ℝ) (C : ℝ) : Prop := ∀ r, 0 < r → g r ≤ C

def Rising (g : ℝ → ℝ) : Prop :=
  ∀ r R : ℝ, 0 < r → r ≤ R → g r ≤ g R

variable {ι : Type*}

def branch (f : ι → ℝ) (t : Tree ι) (d : ℝ → ι → ℝ) (r : ℝ) :=
  dropAt f (d r) r t

def weighted (f : ι → ℝ) (t : Tree ι) (d : ℝ → ι → ℝ) (r : ℝ) :=
  charge f (d r) t

theorem exact_cut (f : ι → ℝ) {t : Tree ι} (ok : smooth t)
    {d : ℝ → ι → ℝ} (inc : ∀ i, Rising (fun r => d r i)) (C : ℝ) :
    Below (branch f t d) C ↔ Below (weighted f t d) C := by
  constructor
  · intro test r pr
    have conv (i) : Tendsto (fun u => shift f (d r) u i) atTop (𝓝 (f i)) := by
      simpa only [shift,sub_zero,id_eq] using
        (((tendsto_const_nhds (x := d r i)).div_atTop (tendsto_id (α := ℝ))).const_sub (f i))
    have cont := (limits (g := shift f (d r)) conv (d r) ok).2
    refine le_of_tendsto cont ?_
    filter_upwards [eventually_ge_atTop r] with u hu
    have pu := pr.trans_le hu
    exact (lower f (d r) pu t).trans
      ((drop_mono f (fun i => inc i _ _ pr hu) pu t).trans (test u pu))
  · intro test r pr
    exact (upper f (d r) pr t).trans (test r pr)

end
end V88.Stable
