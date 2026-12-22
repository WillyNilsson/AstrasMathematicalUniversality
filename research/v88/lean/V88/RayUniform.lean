import V88.RayThreshold

/-! A common linear precision for every expression built from
a finite list, with no bound on its number of direct sums. -/
namespace V88.Stable
open Real Filter Topology V88.Stable.Tree
noncomputable section

variable {ι : Type*}

def Test (f : ι → ℝ) (p : ℝ → ι → ℝ) (t : Tree ι) (w y b : ℝ) :=
  ∀ r : ℝ, 0 < r → comparison w (val f t) y (val (p r) t) (b/r)

def Good (f : ι → ℝ) (p : ℝ → ι → ℝ) (W ε c : ℝ) :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : Tree ι, ∀ w y b : ℝ,
    0 ≤ w → w ≤ W → c*n ≤ b → size f t ≤ n →
    Test f p t w y b → val f t ≤ y+ε*n

theorem at_rate {W ε c a r : ℝ} {f : ι → ℝ} {p : ℝ → ι → ℝ}
    (pa : 0 ≤ a) (pos : 0 < r) (room : a < ε) (wide : r*a < c)
    (low : ∀ i, f i - p r i ≤ a) :
    Good f p W ε c := by
  obtain ⟨N,h⟩ := threshold (f := f) (p := p r) (W := W) pa pos room wide
  refine ⟨N,fun n hn t w y b hw cap big small test =>
    h n hn t w y b hw cap big ?_ (test r pos)⟩
  refine (mono f low t).trans ?_
  have e : charge f (fun _ => a) t = a * size f t := by
    simpa only [mul_one,size] using scale f (fun _ => 1) a t
  exact e.trans_le (mul_le_mul_of_nonneg_left small pa)

theorem stable [Finite ι] {f : ι → ℝ} {p : ℝ → ι → ℝ}
    (lim : ∀ i, Tendsto (fun r => p r i) atTop (𝓝 (f i))) (W : ℝ)
    {ε : ℝ} (pos : 0 < ε) : ∃ c : ℝ, 0 < c ∧ Good f p W ε c := by
  have fit : ∀ᶠ r in atTop, ∀ i, f i - p r i ≤ ε/2 := by
    apply eventually_all.mpr
    intro i
    exact ((tendsto_order.mp (lim i)).1 (f i-ε/2) (by linarith)).mono fun _ e =>
      by linarith
  obtain ⟨r,h,e⟩ := ((eventually_gt_atTop 0).and fit).exists
  exact ⟨r*(ε/2)+1,by positivity,at_rate (by positivity) h (by linarith)
    (lt_add_one _) e⟩

end
end V88.Stable
