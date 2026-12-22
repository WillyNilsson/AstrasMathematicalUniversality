import V87.Envelope

open Function Finset Real NumberField IsDedekindDomain Discrete CatZeroCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace

namespace V87

variable {L : Type} [Field L] [NumberField L] (X : FiltrationCone L)

/-- The regularization as given in abc-lean. -/
noncomputable def filtration : Regularization X where
  H a x := lipschitzHeight a x
  lip _ _ _ := lipschitzHeight_le_add_dist
  approx := by
    intro a x z l
    obtain ⟨u, c, mem, _, lt⟩ := exists_mem_heightWitnesses_of_lt l
    refine ⟨u, c, fun b => ?_, lt⟩
    simpa using lipschitzHeight_le_of_mem (Λ := b) (T := 0) mem

theorem cap_iff {x : X} {c : ℝ} :
    (filtration X).Cap x c ↔ (x, c) ∈ closure (heightWitnesses X) := by
  refine ⟨mem_closure_heightWitnesses, fun h => ?_⟩
  apply closure_minimal _ (filtration X).closed h
  rintro ⟨u, d⟩ mem a
  simpa [filtration] using lipschitzHeight_le_of_mem (Λ := a) (T := 0) (ξ := u) (c := d) mem

variable {X} {G : ℝ≥0} {T : X → ℝ}

/-- The exact augmented inequality for the closed height with local charges. -/
theorem augmented (hT : IsLocalSum G T) : (filtration X).Augmented T := by
  apply (filtration X).of_scale_rule (fun a b => a + b + 3 * G)
  intro a b x y
  exact lipschitzHeight_inf_add_sup_le a b G T

/-- Strengthen the scale in FiltrationCone.lipschitzHeight_inf_add_sup_le. -/
theorem joint_scale (hT : IsLocalSum G T) (a b : ℝ≥0) (x y : X) :
    lipschitzHeight a (x ⊓ y) + lipschitzHeight b (x ⊔ y) + submodularGap T x y ≤
      lipschitzHeight (Regularization.budget G a b) x +
      lipschitzHeight (Regularization.budget G a b) y :=
  (filtration X).at_scale hT.lipschitzWith (augmented hT) a b x y

theorem closed_add (hT : IsLocalSum G T) {x y : X} {c d : ℝ}
    (hx : (filtration X).Cap x c) (hy : (filtration X).Cap y d) :
    (filtration X).Cap (x ∔ y) (c + d - (T x + T y - T (x ∔ y))) := by
  intro a
  change lipschitzHeight a (x ∔ y) ≤ _
  have tx : lipschitzHeight (a + 2 * G) x ≤ c := hx _
  have ty : lipschitzHeight (a + 2 * G) y ≤ d := hy _
  linarith only [tx, ty, hT.lipschitzHeight_coneAdd_sub_le (Λ := a) (x := x) (y := y)]

end V87
