import V88.Amplify

/-!
Project the coefficient lattice modulo the span of the cheap vectors. Short dual
vanishing then allows the target to be written in terms of short projected lifts.
The lattice can be the image of any additive group, without a discreteness assumption.
-/

open Finset Submodule
open scoped RealInnerProductSpace

noncomputable section

namespace V88.Block

section
variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup G] (g : G →+ E) (R : Set E)

/-- The hypothesis only tests short vectors in the dual of the original additive group. -/
def Detect (q : ℝ) (x : G) : Prop :=
  ∀ c : E, ‖c‖ ≤ q → (∀ h, ⟪c, g h⟫ ∈ AddSubgroup.zmultiples (1 : ℝ)) →
    (∀ a ∈ R, ⟪a, c⟫ = 0) → ⟪c, g x⟫ = 0

def lifts (D q : ℝ) : Set E :=
  {b | b ∈ Set.range g ∧ ∃ u ∈ span ℝ R, ‖b + u‖ ≤ 3 * (D ^ 3 / q)}

/-- This is where the transference theorem in the AAC library enters. -/
theorem lift_span {D q : ℝ} (hd : (Module.finrank ℝ E : ℝ) ≤ D) (dp : 0 < D)
    (pos : 0 < q) {x : G} (h : Detect g R q x) :
    g x ∈ span ℝ (lifts g R D q) := by
  let U := (span ℝ R)ᗮ
  let p := U.orthogonalProjectionOnto
  let f : G →+ U := p.toLinearMap.toAddMonoidHom.comp g
  have dim : (Module.finrank ℝ U : ℝ) ≤ D := (Nat.cast_le.mpr U.finrank_le).trans hd
  have dual (c : U) (t : G) : ⟪c, f t⟫ = ⟪(c : E), g t⟫ :=
    U.inner_orthogonalProjectionOnto_eq_of_mem_left c (g t)
  have gen : x ∈ AddSubgroup.closure {a | ‖f a‖ ≤ 3 * (D ^ 3 / q)} := by
    refine f.mem_closure_of_dual dim dp pos ?_
    intro c cq ints
    rw [dual]
    refine h c cq (fun t => (dual c t) ▸ ints t) ?_
    intro a ha
    exact (mem_orthogonal _ _).mp c.property a (subset_span ha)
  let W := (span ℝ (lifts g R D q)).toAddSubgroup.comap g
  suffices AddSubgroup.closure {a | ‖f a‖ ≤ 3 * (D ^ 3 / q)} ≤ W from this gen
  refine W.closure_le.mpr (fun a ha => ?_)
  change g a ∈ span ℝ (lifts g R D q)
  have diff : g a - U.starProjection (g a) ∈ span ℝ R := by
    simp [U]
  refine subset_span ⟨⟨a, rfl⟩, -(g a - U.starProjection (g a)), neg_mem diff, ?_⟩
  rw [← sub_eq_add_neg, sub_sub_cancel]
  exact ha

end

variable {ι : Type} [Fintype ι] [DecidableEq ι] {E G : ι → Type}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] [∀ i, AddCommGroup (G i)]

/-- The block test in one inequality. All the permitted exceptional blocks can
be tested on arbitrary vectors. Integrality is used only on the lattice. -/
theorem obstruction (g : ∀ i, G i →+ E i) (R : ∀ i, Set (E i))
    (Ψ : ContinuousMultilinearMap ℝ E ℝ)
    (D B q : ι → ℝ) (H : Set (Finset ι))
    (hd : ∀ i, (Module.finrank ℝ (E i) : ℝ) ≤ D i)
    (dp : ∀ i, 0 < D i) (pos : ∀ i, 0 < q i)
    (integer : ∀ v, (∀ i, v i ∈ Set.range (g i)) → ∃ z : ℤ, Ψ v = (z : ℝ))
    (lattice : ∀ i, R i ⊆ Set.range (g i))
    (bound : ∀ i, ∀ b ∈ R i, ‖b‖ ≤ B i)
    (kill : ∀ s ∈ H, ∀ v, (∀ i ∉ s, v i ∈ R i) → Ψ v = 0)
    {x : ∀ i, G i} (detect : ∀ i, Detect (g i) (R i) (q i) (x i))
    (hne : Ψ (fun i => g i (x i)) ≠ 0) :
    ∃ t : Finset ι, t ∉ H ∧
      1 ≤ ‖Ψ‖ * ∏ i, t.piecewise (fun j => 3 * (D j ^ 3 / q j)) B i := by
  refine amplify Ψ (fun i => lifts (g i) (R i) (D i) (q i)) R B _ H ?_ bound
    (fun _ _ h => h.2) ?_ (fun i => lift_span (g i) (R i) (hd i) (dp i) (pos i) (detect i)) hne
  · intro v hv
    exact integer v fun i => (hv i).elim (fun h => h.1) (fun h => lattice i h)
  · intro s hs v hv
    exact kill s hs v fun i hi => by simpa [choices, hi] using hv i

end V88.Block
