import Lib.GeometryOfNumbers.Transference
import Mathlib.Analysis.Normed.Module.Multilinear.Basic

/-!
Amplify short-form tests across blocks, without multiplying two-error approximations.
The set of permitted exceptional blocks need not be specified by a cardinality cutoff.
-/

open Finset Submodule
open scoped RealInnerProductSpace

noncomputable section

namespace V88.Block

variable {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace ℝ (E i)] (f : MultilinearMap (RingHom.id ℝ) E ℝ)

/-- Nonvanishing can be witnessed on generators in every slot simultaneously. -/
theorem witness (R : ∀ i, Set (E i)) {x : ∀ i, E i} (hx : ∀ i, x i ∈ span ℝ (R i))
    (hne : f x ≠ 0) : ∃ v, (∀ i, v i ∈ R i) ∧ f v ≠ 0 := by
  classical
  suffices ∀ s : Finset ι, ∃ v, (∀ i ∈ s, v i ∈ R i) ∧
      (∀ i ∉ s, v i ∈ span ℝ (R i)) ∧ f v ≠ 0 by
    obtain ⟨v, h, _, hv⟩ := this univ
    exact ⟨v, fun i => h i (mem_univ i), hv⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨x, by simp, fun i _ => hx i, hne⟩
  | @insert i s hi ih =>
    obtain ⟨v, h, rem, hv⟩ := ih
    have step : ∃ a ∈ R i, f (Function.update v i a) ≠ 0 := by
      by_contra! hzero
      have le : span ℝ (R i) ≤ LinearMap.ker (f.toLinearMap v i) :=
        span_le.mpr fun a ha => LinearMap.mem_ker.mpr (hzero a ha)
      have := LinearMap.mem_ker.mp (le (rem i hi))
      exact hv (by simpa using this)
    obtain ⟨a, ha, ne⟩ := step
    refine ⟨Function.update v i a, ?_, ?_, ne⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa using ha
      · have : j ≠ i := ne_of_mem_of_not_mem hj hi
        simpa [this] using h j hj
    · intro j hj
      have : j ≠ i := by rintro rfl; simp at hj
      simpa [this] using rem j (fun h => hj (mem_insert_of_mem h))

/-- The selected factors on a prescribed set of blocks and the cheap factors elsewhere. -/
def choices (L R : ∀ i, Set (E i)) (s : Finset ι) (i : ι) : Set (E i) := by
  classical
  exact if i ∈ s then L i else R i

/-- If the minimal set of exceptional blocks is t, perturbing its entries by any
combination of cheap vectors preserves the value. -/
theorem perturb (L R : ∀ i, Set (E i)) {t : Finset ι} {v u : ∀ i, E i}
    (hv : ∀ i, v i ∈ choices L R t i) (hu : ∀ i ∈ t, u i ∈ span ℝ (R i))
    (elsewhere : ∀ i ∉ t, u i = v i)
    (small : ∀ s : Finset ι, s ⊂ t → ∀ w, (∀ i, w i ∈ choices L R s i) → f w = 0)
    [DecidableEq ι] :
    f (t.piecewise (v + u) u) = f v := by
  classical
  rw [f.map_piecewise_add, sum_eq_single_of_mem t (mem_powerset.mpr (Subset.rfl))]
  · have eq : t.piecewise v u = v := by
      funext i
      by_cases hi : i ∈ t
      · simp [hi]
      · simp [hi, elsewhere i hi]
    rw [eq]
  · intro s hs hne
    have sub := mem_powerset.mp hs
    by_contra h
    obtain ⟨w, hw, hn⟩ := witness f (choices L R s) (x := s.piecewise v u) (by
      intro i
      by_cases hi : i ∈ s
      · exact subset_span (by simpa [choices, hi, sub hi] using hv i)
      · by_cases ht : i ∈ t
        · simpa [choices, hi] using hu i ht
        · exact subset_span (by simpa [choices, hi, ht, elsewhere i ht] using hv i)) h
    exact hn (small s (Finset.ssubset_iff_subset_ne.mpr ⟨sub, hne⟩) w hw)

/-- A nonzero integer forces the norm of the form to pay for every block outside
the permitted family. No bound on the sizes of the lifts themselves is needed. -/
theorem amplify (Ψ : ContinuousMultilinearMap ℝ E ℝ)
    (L R : ∀ i, Set (E i)) (B δ : ι → ℝ)
    (H : Set (Finset ι)) [DecidableEq ι]
    (integral : ∀ v, (∀ i, v i ∈ L i ∪ R i) → ∃ z : ℤ, Ψ v = (z : ℝ))
    (cheap : ∀ i, ∀ b ∈ R i, ‖b‖ ≤ B i)
    (near : ∀ i, ∀ b ∈ L i, ∃ u ∈ span ℝ (R i), ‖b + u‖ ≤ δ i)
    (kill : ∀ s ∈ H, ∀ v, (∀ i, v i ∈ choices L R s i) → Ψ v = 0)
    {x : ∀ i, E i} (hx : ∀ i, x i ∈ span ℝ (L i))
    (hne : Ψ x ≠ 0) :
    ∃ t : Finset ι, t ∉ H ∧ 1 ≤ ‖Ψ‖ * ∏ i, t.piecewise δ B i := by
  classical
  let S : Set (Finset ι) := {s | ∃ v, (∀ i, v i ∈ choices L R s i) ∧ Ψ v ≠ 0}
  have start : univ ∈ S := by
    obtain ⟨v, h, ne⟩ := witness Ψ.toMultilinearMap L hx hne
    exact ⟨v, by simpa [choices] using h, ne⟩
  obtain ⟨t, ⟨v, hv, hn⟩, minimal⟩ :=
    S.exists_min_image card (Set.toFinite _) ⟨_, start⟩
  refine ⟨t, fun ht => hn (kill t ht v hv), ?_⟩
  obtain ⟨z, hz⟩ := integral v (by
    intro i
    by_cases h : i ∈ t
    · exact Or.inl (by simpa [choices, h] using hv i)
    · exact Or.inr (by simpa [choices, h] using hv i))
  have one : 1 ≤ ‖Ψ v‖ := by
    have ne : z ≠ 0 := by rintro rfl; simp [hz] at hn
    rw [hz, Real.norm_eq_abs]
    exact_mod_cast Int.one_le_abs ne
  have shift (i) : ∃ a : E i,
      (i ∈ t → a ∈ span ℝ (R i) ∧ ‖v i + a‖ ≤ δ i) ∧ (i ∉ t → a = v i) := by
    by_cases hi : i ∈ t
    · obtain ⟨a, ha, bd⟩ := near i (v i) (by simpa [choices, hi] using hv i)
      exact ⟨a, fun _ => ⟨ha, bd⟩, by simp [hi]⟩
    · exact ⟨v i, by simp [hi]⟩
  choose u hu hvu using shift
  have same := perturb Ψ.toMultilinearMap L R hv (fun i hi => (hu i hi).1) hvu
    (by
      intro s hs w hw
      by_contra he
      exact (card_lt_card hs).not_ge (minimal s ⟨w, hw, he⟩))
  let p := t.piecewise (v + u) u
  change Ψ p = Ψ v at same
  have bd (i) : ‖p i‖ ≤ t.piecewise δ B i := by
    by_cases hi : i ∈ t
    · simpa [p, hi] using (hu i hi).2
    · have h := cheap i (v i) (by simpa [choices, hi] using hv i)
      simpa [p, hi, hvu i hi] using h
  rw [← same] at one
  exact one.trans ((Ψ.le_opNorm p).trans (mul_le_mul_of_nonneg_left
    (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => bd i)) (norm_nonneg _)))

end V88.Block
