import V88.Extend
import New.Model.Gaussian.Rank.MatrixLayout

/-! A local witness on the constant ring lifts to a LocalFunctional from AAC.
Use a separate copy of the ring because its local seminorm is zero. -/

open Tensor TensorClass NumberField

noncomputable section

namespace V88.Constants

variable {A : Type} [CommRing A] (v : ValuedPoint A)

def Base (_ : ValuedPoint A) : Type := A

instance : ValuedSeminormedRing (Base v) :=
  { (inferInstance : CommRing A), (0 : AddGroupSeminorm A).toSeminormedAddCommGroup with
    norm_mul_le _ _ := (mul_zero 0).ge
    abv := v.val
    norm_one_le := zero_le_one }

instance [IsDomain A] : IsDomain (Base v) := inferInstanceAs (IsDomain A)

def incl : Base v →+* v.Ω := (algebraMap A v.Ω : A →+* v.Ω)

theorem isometry (a : Base v) : abv v.Ω (incl v a) = abv (Base v) a := by
  have h (x : A) : abv v.Ω (algebraMap A v.Ω x) = v.val x := by simp
  exact h a

theorem transfer [IsDomain A] (ker : ∀ a, v.val a = 0 → a = 0) (V : Type) :
    Change.Transfers (incl v) V :=
  Change.relation _ (isometry v) ker (fun _ => rfl) v.norm_eq_zero

section

variable {K : Type} [Field K] [NumberField K]
    (F : GeodesicFunctional (𝓞 K)) (σ : ValuedPoint (𝓞 K))

/-- The extra conditions on constant tensors used in LocalFunctional. -/
def Allowed (g : Functional (Base σ) Plane) : Prop :=
  (∀ T : TensorClass (𝓞 K) Plane, g T ≤ F T) ∧
  ∀ {n : ℕ} (y : Fin (n+1) → Plane), g.comap y (ghz Bool) = F.comap y (ghz Bool)

omit [NumberField K] in
theorem diagonal (G : Functional σ.Ω Plane) (g : Functional (Base σ) Plane)
    (same : ∀ T, G (TensorClass.map (incl σ) T) = g T)
    {n : ℕ} (y : Fin (n+1) → Plane) :
    G.comap y (ghz Bool) = g.comap y (ghz Bool) := by
  change G (push y (ghz Bool)) = g (push y (ghz Bool))
  rw [← same, map_push, map_ghz]

theorem lift_iff (ker : ∀ a, σ.val a = 0 → a = 0) (g : Functional (Base σ) Plane) :
    Allowed F σ g ↔ ∃ G : F.LocalFunctional σ,
      ∀ T, G.toFunctional (TensorClass.map (incl σ) T) = g T := by
  constructor
  · rintro ⟨le, diag⟩
    obtain ⟨G, same⟩ := Change.extend _ (transfer σ ker Plane) 0 g
    refine ⟨{ G with
      comap_ghz := fun y => (diagonal σ G g same y).trans (diag y)
      le := fun T => (same T).le.trans (le T) }, same⟩
  · rintro ⟨G, same⟩
    exact ⟨fun T => (same T).ge.trans (G.le T), fun y =>
      (diagonal σ G.toFunctional g same y).symm.trans (G.comap_ghz y)⟩

/-- Every local witness restricts to a genuine functional over the constant ring. -/
theorem restrict (ker : ∀ a, σ.val a = 0 → a = 0) (G : F.LocalFunctional σ) :
    ∃ g : Functional (Base σ) Plane, Allowed F σ g ∧
      ∀ T, G.toFunctional (TensorClass.map (incl σ) T) = g T := by
  let g := Change.restrict _ (transfer σ ker Plane) G.toFunctional
  have same (T) : G.toFunctional (TensorClass.map (incl σ) T) = g T := rfl
  exact ⟨g, (lift_iff F σ ker g).mpr ⟨G, same⟩, same⟩

end
end V88.Constants
