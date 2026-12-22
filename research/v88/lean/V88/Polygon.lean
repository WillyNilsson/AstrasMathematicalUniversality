import V88.Fixed
import V88.FieldPrice
import V88.Minkowski

/-! Four-point equation for the actual GHZ rates on calibrated placements. -/

open Tensor TopologicalSpace NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open OAI.NumberTheory.Transcendence.Tensor.Flat
open V87.Triangle
open scoped Classical Pointwise

noncomputable section

namespace V88.Radial

variable {K : Type} [Field K] [NumberField K]
    (F : GeodesicFunctional (𝓞 K)) [F.IsHomogeneous]

def body (s : Finset Point) (hs : s.Nonempty) : NonemptyCompacts Plane :=
  ⟨⟨Fixed.place '' (s : Set Point), (s.finite_toSet.image _).isCompact⟩,
    (Finset.coe_nonempty.mpr hs).image _⟩

omit [F.IsHomogeneous] in
theorem rate_body (s : Finset Point) (hs : s.Nonempty) :
    Format.rate (F.toFunctional.comap Fixed.place) s = F.ghzRateOn (body s hs) := by
  let : Nonempty s := hs.to_subtype
  let y (i : s) := Fixed.place i
  have eq : Format.rate (F.toFunctional.comap Fixed.place) s = F.ghzRate y := by
    unfold Format.rate Functional.ghzRate
    rw [Functional.comap_comap]
    rfl
  rw [eq]
  refine le_antisymm (F.ghzRate_le_ghzRateOn (fun i => ⟨i.val,i.property,rfl⟩)) ?_
  refine ciSup_le fun z => F.ghzRate_mono ?_
  rintro _ ⟨i,rfl⟩
  obtain ⟨p,hp,e⟩ := (z.2 i).property
  exact ⟨⟨p,hp⟩,e⟩

omit [F.IsHomogeneous] in
theorem same_hull (A B : NonemptyCompacts Plane)
    (e : convexHull ℝ (A : Set Plane) = convexHull ℝ (B : Set Plane)) :
    F.ghzRateOn A = F.ghzRateOn B :=
  (F.ghzRateOn_le_of_subset_convexHull ((subset_convexHull ..).trans e.le)).antisymm
    (F.ghzRateOn_le_of_subset_convexHull ((subset_convexHull ..).trans e.ge))

theorem rate_split (s : Finset Point) (a b z : Point)
    (seg : z ∈ segment ℝ a b) (inside : z ∈ convexHull ℝ (s : Set Point)) :
    let V := Format.rate (F.toFunctional.comap Fixed.place)
    V (insert a (insert b s)) + V s = V (insert a s) + V (insert b s) := by
  have hs : s.Nonempty := by
    rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]
    exact ⟨z,inside⟩
  dsimp only
  rw [rate_body F _ (Finset.insert_nonempty ..), rate_body F _ hs,
      rate_body F _ (Finset.insert_nonempty ..), rate_body F _ (Finset.insert_nonempty ..),
      ← F.ghzRateOn_add, ← F.ghzRateOn_add]
  apply same_hull
  have e : Fixed.place z ∈ segment ℝ (Fixed.place a) (Fixed.place b) := by
    rw [← convexHull_pair] at seg ⊢
    simpa only [Fixed.place.image_convexHull, Set.image_insert_eq, Set.image_singleton]
      using Set.mem_image_of_mem Fixed.place seg
  have h : Fixed.place z ∈ convexHull ℝ (Fixed.place '' (s : Set Point)) := by
    rw [← Fixed.place.image_convexHull]
    exact Set.mem_image_of_mem _ inside
  rw [NonemptyCompacts.coe_add, NonemptyCompacts.coe_add]
  have support (u : Finset Point) (hu : u.Nonempty) :
      (body u hu : Set Plane) = Fixed.place '' (u : Set Point) := rfl
  simp only [support, Finset.coe_insert, Set.image_insert_eq]
  exact hull_split _ _ _ _ e h

end V88.Radial
