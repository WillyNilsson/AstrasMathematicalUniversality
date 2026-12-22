import V88.RayRound

/-! A family of tests on products is enough for expressions with
both operations. No common maximizer is assumed. -/
namespace V88.Stable
open V88.Stable.Tree
noncomputable section
variable {ι : Type*} [Fintype ι]

theorem from_products {A : (ι → ℝ) → Prop} {g d : ι → ℝ}
    (cap : ∀ p, A p → ∀ i, -d i ≤ g i-p i) (pd : ∀ i, 0 ≤ d i)
    (test : ∀ m : ι → ℕ, ∃ p, A p ∧ (∑ i, (m i:ℝ)*(g i-p i)) ≤ 0)
    (t : Tree ι) (z : ℝ) (high : ∀ p, A p → val p t ≤ z) :
    val g t ≤ z := by
  by_contra! h
  obtain ⟨a,pa,eq⟩ := weights g t
  obtain ⟨p,hp,e⟩ := rounded cap pd test a pa _ (sub_pos.mpr h)
  rw [← eq (fun i => g i-p i)] at e
  have cmp := (loss (f := g) (p := p) (fun _ => le_rfl) t).trans_lt e
  linarith [high p hp]

theorem from_budget {A : ℝ → (ι → ℝ) → Prop} {f d : ι → ℝ} {a c ε : ℝ}
    (cap : ∀ r : ℝ, 0 < r → ∀ p, A r p → ∀ i, p i ≤ f i) (pd : ∀ i, 0 ≤ d i)
    (test : ∀ r : ℝ, 0 < r → ∀ m : ι → ℕ,
      ∃ p, A r p ∧ (∑ i, (m i:ℝ)*(f i-d i/r-p i)) ≤ 0)
    (pa : 0 ≤ a) (lt : a < c) (pos : 0 < ε) (W : ℝ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ t : Tree ι, ∀ w y b : ℝ,
      0 ≤ w → w ≤ W → c*n ≤ b → charge f d t ≤ a*n →
      (∀ r : ℝ, 0 < r → ∀ p, A r p → comparison w (val f t) y (val p t) (b/r)) →
      val f t ≤ y+ε*n := by
  let g (r : ℝ) (i : ι) := f i-d i/r
  have low (r : ℝ) (hr : 0 < r) (i : ι) : r*(f i-g r i) ≤ d i := by
    unfold g
    rw [sub_sub_cancel,mul_div_cancel₀ _ hr.ne']
  obtain ⟨N,h⟩ := budget low pa lt pos W
  refine ⟨N,fun n hn t w y b hw room big small all =>
    h n hn t w y b hw room big small ?_⟩
  intro r hr
  have hit (p) (hp : A r p) (i) : -(d i/r) ≤ g r i-p i := by
    unfold g
    linarith [cap r hr p hp i]
  exact from_products hit (fun i => div_nonneg (pd i) hr.le) (test r hr) t _ (all r hr)

end
end V88.Stable
