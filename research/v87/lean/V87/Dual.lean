import V87.Sample
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation

open Function Finset
open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.MixedTate.Interpolation
open scoped Classical

/-!
Price tests and exact conservation. The first statement allows an arbitrary
finite menu of admissible mixtures. No differentiability or positivity of a
maximizing distribution is needed.
-/

noncomputable section

namespace V87.Menu

variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem mix (p : T → E) (x : E) :
    x ∈ convexHull ℝ (Set.range p) ↔ ∃ ρ : Law T, ρ.avg p = x := by
  constructor
  · intro hx
    obtain ⟨ι, _, w, z, hw, h, mem, hz⟩ := mem_convexHull_iff_exists_fintype.mp hx
    choose g hg using mem
    let ν := Law.ofWeights univ w (fun i _ => mem_univ i) hw h
    refine ⟨ν.map g, ?_⟩
    rw [Law.avg_map, Law.avg_eq_sum _ _ (subset_univ _)]
    simp only [ν, Law.weight_ofWeights, hg, hz]
  · rintro ⟨ρ, rfl⟩
    refine mem_convexHull_of_exists_fintype (fun a : ρ.supp => ρ.weight a)
      (fun a => p a.val) (fun _ => ρ.nonneg _) ?_ (fun _ => Set.mem_range_self _) ?_
    · rw [← ρ.supp.attach_eq_univ]
      exact (sum_attach ρ.supp ρ.weight).trans ρ.total
    · rw [← ρ.supp.attach_eq_univ]
      exact sum_attach ρ.supp (fun i => ρ.weight i • p i)

private theorem pair (ρ : Law T) (X : T → E) (b : T → ℝ) :
    ρ.avg (fun z => (X z, b z)) = (ρ.avg X, ρ.avg b) := by
  ext <;> simp [Law.avg, Prod.fst_sum, Prod.snd_sum]

private theorem split (f : E × ℝ →L[ℝ] ℝ) (x : E) (r : ℝ) :
    f (x, r) = f (x, 0) + r * f (0, 1) := by
  have e : (x, r) = (x, (0 : ℝ)) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
  rw [e, map_add, map_smul, smul_eq_mul]

variable [Finite T]

/-- Every linear perturbation can attain the threshold if and only if a
mixture can attain it while conserving the specified features exactly. -/
theorem dual (X : T → E) (b : T → ℝ) (x : E) (h : ∃ ρ : Law T, ρ.avg X = x) (t : ℝ) :
    (∀ g : E →L[ℝ] ℝ, ∃ z, t + g x ≤ b z + g (X z)) ↔
      ∃ ρ : Law T, ρ.avg X = x ∧ t ≤ ρ.avg b := by
  constructor
  · intro test
    by_contra bad
    let G (z : T) := (X z, b z)
    have miss : (x,t) ∉ convexHull ℝ (Set.range G) := by
      intro hx
      obtain ⟨ρ, he⟩ := (mix G _).mp hx
      unfold G at he
      rw [pair, Prod.mk.injEq] at he
      exact bad ⟨ρ, he.1, he.2.ge⟩
    obtain ⟨f, u, low, high⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ _) ((Set.finite_range G).isCompact_convexHull ℝ).isClosed miss
    obtain ⟨σ, hs⟩ := h
    have hu := low _ ((mix G _).mpr ⟨σ, rfl⟩)
    have ht : σ.avg b < t := lt_of_not_ge (fun hb => bad ⟨σ, hs, hb⟩)
    unfold G at hu
    rw [pair, hs, split] at hu
    rw [split] at high
    let c := f (0, 1)
    have pos : 0 < c := by
      by_contra! hle
      have hh := mul_le_mul_of_nonpos_right ht.le hle
      exact (not_lt.mpr (add_le_add_right hh _)) (hu.trans high)
    let g : E →L[ℝ] ℝ := c⁻¹ • (f.comp (ContinuousLinearMap.inl ℝ E ℝ))
    have eval (y : E) : g y = c⁻¹ * f (y,0) := rfl
    obtain ⟨z, hz⟩ := test g
    rw [eval, eval] at hz
    field_simp at hz
    have hlow := low (G z) (subset_convexHull ℝ _ (Set.mem_range_self _))
    unfold G at hlow
    rw [split] at hlow
    unfold c at hz
    linarith
  · rintro ⟨ρ, rfl, ht⟩ g
    obtain ⟨z, _, best⟩ := ρ.supp.exists_max_image (fun z => b z + g (X z)) ρ.nonempty
    refine ⟨z, le_trans ?_ (ρ.avg_le (f := fun z => b z + g (X z)) best)⟩
    rw [Law.avg_add]
    exact add_le_add ht (ρ.map_avg_linear g.toLinearMap X).le


variable {α : Type} [Fintype α]

private def basis (x : α) : α → ℝ := fun y => if x = y then 1 else 0

omit [Fintype α] in
private theorem capacity (μ : Law α) (a : α) : (μ.avg basis) a = μ.weight a := by
  rw [μ.weight_eq a]
  simp [Law.avg, basis]

/-- Preserving the law is the exact dual condition when the reward of
each individual label can be chosen independently. -/
theorem conserve (p : T → Law α) (b : T → ℝ) (μ : Law α)
    (h : ∃ ρ : Law T, ρ.bind p = μ) (t : ℝ) :
    (∀ c : α → ℝ, ∃ z, t + μ.avg c ≤ b z + (p z).avg c) ↔
      ∃ ρ : Law T, ρ.bind p = μ ∧ t ≤ ρ.avg b := by
  constructor
  · intro test
    obtain ⟨σ, hs⟩ := h
    let X (z : T) := (p z).avg basis
    have e : σ.avg X = μ.avg basis := by rw [← hs, Law.avg_bind]
    have h' : ∀ g : (α → ℝ) →L[ℝ] ℝ, ∃ z, t + g (μ.avg basis) ≤ b z + g (X z) := by
      intro g
      obtain ⟨z, hz⟩ := test (fun i => g (basis i))
      exact ⟨z, (add_le_add_right (μ.map_avg_linear g.toLinearMap basis).le _).trans
        (hz.trans (add_le_add_right ((p z).map_avg_linear g.toLinearMap basis).ge _))⟩
    obtain ⟨ρ, he, ht⟩ := (dual X b _ ⟨σ, e⟩ t).mp h'
    refine ⟨ρ, ?_, ht⟩
    apply Law.ext
    intro i
    rw [← capacity, ← capacity, Law.avg_bind]
    exact congrFun he i
  · rintro ⟨ρ, rfl, ht⟩ c
    obtain ⟨z, _, best⟩ := ρ.supp.exists_max_image (fun z => b z + (p z).avg c) ρ.nonempty
    refine ⟨z, le_trans ?_ (ρ.avg_le (f := fun z => b z + (p z).avg c) best)⟩
    rw [Law.avg_add, Law.avg_bind]
    exact add_le_add_left ht _

end V87.Menu
