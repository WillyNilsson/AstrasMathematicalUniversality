import V88.Rates
import New.Model.Geodesic.Basic
import OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Rigidity

/-!
The actual AAC plane satisfies the OpenAI shifted crossing condition.
We keep the same functional throughout, with no choice of new placements
after the points in the cost inequality have been specified.
-/

open Tensor Real Filter Topology
open OAI.NumberTheory.Transcendence.Shared.SpectralBooks

noncomputable section

namespace V88.Rigid

def Test {E : Type} [AddCommGroup E] [Module ℝ E] (N : Seminorm ℝ E) : Prop :=
  ∀ x y, N x = 1 → N y = 1 → ∀ t u δ : ℝ, 0 < t → 0 < u →
    -(t^2 + u^2) < δ → δ < t^2 + u^2 → ∀ p m,
    t + u ≤ max (t*N (x-p) + u*N (y-p) + N p * √(t^2 + u^2 + δ))
      (t*N (x-m) + u*N (-y-m) + N m * √(t^2 + u^2 - δ))

private theorem inner_laws {E : Type} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (N : Seminorm ℝ E)
    (pos : ∀ x ≠ 0, 0 < N x) (h : Test N) :
    ∀ x y, N (x+y)^2 + N (x-y)^2 = 2 * (N x^2 + N y^2) := by
  let a : AddGroupNorm E := ⟨N.toAddGroupSeminorm, fun x hx =>
    by_contra fun hne => (pos x hne).ne' hx⟩
  let : NormedAddCommGroup E := a.toNormedAddCommGroup
  let : NormedSpace ℝ E := ⟨fun t x => (map_smul_eq_mul N t x).le⟩
  have hc : ShiftedCrossingCost E := h
  obtain ⟨ip⟩ := hc.innerProductSpace
  exact fun x y => parallelogram_law_with_norm ℝ x y

variable {K : Type} [ValuedSeminormedRing K] (F : GeodesicFunctional K)

private theorem opp (x : Plane) : F.dist x (-x) = 2 * F.norm x := by
  rw [GeodesicFunctional.dist_eq_norm_sub, show -x - x = (-2 : ℝ) • x by module,
    map_smul_eq_mul, Real.norm_eq_abs]
  norm_num

private theorem turn (x y : Plane) : F.dist x y = F.norm (x-y) := by
  rw [F.dist_comm, F.dist_eq_norm_sub]

private theorem both (x y : Plane) : F.dist (-x) (-y) = F.norm (x-y) := by
  rw [F.dist_eq_norm_sub, neg_sub_neg]

theorem crossing : Test F.norm := by
  intro x y hx hy t u δ ht hu hl hr p m
  let z : Fin 8 → Plane := ![x,-x,y,-y,p,-p,m,-m]
  have h := Crossing.limiting (F.comap z) 0 1 2 3 4 5 6 7 t u δ ht hu hl hr
  simp only [Crossing.cost, Functional.dist_comap] at h
  change F.dist x (-x)*t + F.dist y (-y)*u ≤ max
      ((F.dist x p + F.dist (-x) (-p))*t + (F.dist y p + F.dist (-y) (-p))*u +
        F.dist p (-p)*√(t^2+u^2+δ))
      ((F.dist x m + F.dist (-x) (-m))*t + (F.dist (-y) m + F.dist y (-m))*u +
        F.dist m (-m)*√(t^2+u^2-δ)) at h
  have aux : F.dist y (-m) = F.norm (-y-m) := by
    simpa only [neg_neg] using both F (-y) m
  rw [opp,opp,opp,opp,both,both,both,aux,turn F x p,turn F x m,turn F y p,turn F (-y) m,
    hx,hy,le_max_iff] at h
  rw [le_max_iff]
  rcases h with h | h
  · left
    linarith
  · right
    linarith

theorem parallelogram (x y : Plane) :
    F.norm (x+y)^2 + F.norm (x-y)^2 = 2 * (F.norm x^2 + F.norm y^2) :=
  inner_laws F.norm F.norm_pos (crossing F) x y

end V88.Rigid
