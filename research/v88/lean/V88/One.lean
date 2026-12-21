import V87.Coupled

/-!
A single free placement matches the three sides. It does not impose
a prescribed orientation or an isometry on the whole plane.
-/

open Tensor NumberField Real
open OAI.NumberTheory.ExtendedRiemannHypothesis
open V87

noncomputable section

namespace V88.One

variable {L K : Type} [Field L] [NumberField L] [Field K]
  (F : GeodesicFunctional (𝓞 L))

private def arc (t : ℝ) : Plane := (1-2*t, t*(1-t))

private theorem arc_ne (t : ℝ) : arc t ≠ 0 := by
  intro h
  have a : 1-2*t = 0 := congrArg Prod.fst h
  have b : t*(1-t) = 0 := congrArg Prod.snd h
  rcases mul_eq_zero.mp b with h'|h' <;> linarith

private def unitAt (t : ℝ) : Plane := (F.norm (arc t))⁻¹ • arc t

private theorem unit_norm (t : ℝ) : F.norm (unitAt F t) = 1 := by
  have h := F.norm_pos _ (arc_ne t)
  rw [unitAt, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]
  exact inv_mul_cancel₀ h.ne'

private theorem move : Continuous (unitAt F) := by
  have ha : Continuous arc := by unfold arc; fun_prop
  have hc : Continuous F.norm := F.norm.convexOn.locallyLipschitz.continuous
  exact ((hc.comp ha).inv₀ (fun t => (F.norm_pos _ (arc_ne t)).ne')).smul ha

private theorem ends : unitAt F 1 = -unitAt F 0 := by
  have h : arc 1 = -arc 0 := by ext <;> norm_num [arc]
  simp [unitAt, h]

theorem sides {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (lo : |b-a| ≤ c) (hi : c ≤ a+b) :
    ∃ u v : Plane, F.dist 0 u = a ∧ F.dist 0 v = b ∧ F.dist u v = c := by
  let u := a • unitAt F 0
  let f (t : ℝ) := F.norm (b • unitAt F t - u)
  have hc : Continuous F.norm := F.norm.convexOn.locallyLipschitz.continuous
  have h : Continuous f := hc.comp (((move F).const_smul b).sub continuous_const)
  have start : f 0 = |b-a| := by
    simp [f, u, ← sub_smul, map_smul_eq_mul, unit_norm]
  have finish : f 1 = a+b := by
    show F.norm (b • unitAt F 1 - a • unitAt F 0) = _
    rw [ends, smul_neg, ← neg_smul, ← sub_smul, map_smul_eq_mul, unit_norm,
      mul_one, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  obtain ⟨t, ht⟩ := intermediate_value_univ 0 1 h
    (show c ∈ Set.Icc (f 0) (f 1) by rw [start,finish]; exact ⟨lo,hi⟩)
  refine ⟨u,b • unitAt F t,?_,?_,?_⟩
  · simp [GeodesicFunctional.dist_eq_norm_sub, u, map_smul_eq_mul, unit_norm, abs_of_nonneg ha]
  · simp [GeodesicFunctional.dist_eq_norm_sub, map_smul_eq_mul, unit_norm, abs_of_nonneg hb]
  · rw [F.dist_eq_norm_sub]
    exact ht

theorem match_sides (x y : Triangle.Point) :
    ∃ u v : Plane, F.dist 0 u = dist 0 x ∧ F.dist 0 v = dist 0 y ∧
      F.dist u v = dist x y := by
  apply sides F dist_nonneg dist_nonneg
  · rw [dist_comm x y]
    simpa only [dist_comm y 0, dist_comm x 0] using abs_dist_sub_le y x 0
  · simpa only [dist_comm x 0] using dist_triangle x 0 y

/-- The selected sites are independent of both reports and of the input alphabet. -/
theorem one_placement [F.IsHomogeneous] (p : PlanePrice (trivAV K)) (x y : Triangle.Point) :
    ∃ u v : Plane, ∀ {Ω X Y D E : Type} [Fintype Ω] [Nonempty Ω]
      [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
      [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]
      (f : Ω ≃ X × D) (g : Ω ≃ Y × E),
      Function.Injective (fun s => ((f s).1,(g s).1)) →
      p.center (FiniteRegion.duplicate x y (fun s => (f s).1) (fun s => (g s).1)) =
        log ((Region.duplicate u v (fun s => (f s).1) (fun s => (g s).1)).size F 1) := by
  obtain ⟨u,v,hu,hv,hd⟩ := match_sides F x y
  refine ⟨u,v,?_⟩
  intro Ω X Y D E _ _ _ _ _ _ _ _ _ _ f g hinj
  rw [FiniteRegion.duplicate_size p x y f g hinj, Region.duplicate_size F u v f g hinj,
    hu,hv,hd]

end V88.One
