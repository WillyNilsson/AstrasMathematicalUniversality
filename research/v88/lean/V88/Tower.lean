import V88.Ground
import New.Model.Geodesic.Main

/-!
Prescribe a minimal global witness before changing the number field. Compactness
allows minimization below its extension. On restriction, minimality over the
smaller number field then forces equality on every old tensor.
-/

open NumberField Tensor TensorClass

noncomputable section

namespace V88.Tower

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L]

/-- Retain the inequality furnished by the proof of AAC's exists_isMinimal. -/
theorem below (F : Functional (𝓞 K) Plane) :
    ∃ G : Functional (𝓞 K) Plane, (⇑G ≤ F) ∧ G.dist = F.dist ∧ G.IsMinimal := by
  have closed : IsClosed {g : Functional (𝓞 K) Plane | g.dist = F.dist} :=
    isClosed_eq (by fun_prop) continuous_const
  have compact := Functional.isCompact_of_dist_le closed 0
    fun p => ⟨_, fun _ eq => (congrFun₂ eq 0 p).le⟩
  obtain ⟨_, le, ⟨g, same : g.dist = F.dist, rfl⟩, minimal⟩ :=
    (compact.image continuous_induced_dom).exists_le_minimal ⟨F, rfl, rfl⟩
  exact ⟨g, le, same, rfl, fun h eq => minimal ⟨h, eq.trans same, rfl⟩⟩

variable (L) [Algebra K L]

def back (G : Functional (𝓞 L) Plane) : Functional (𝓞 K) Plane :=
  Change.restrict (Trace.inc K L) (Trace.transfers K L _) G

theorem back_apply (G : Functional (𝓞 L) Plane) (a : TensorClass (𝓞 K) Plane) :
    back L G a = G (TensorClass.map (Trace.inc K L) a) := rfl

theorem back_dist (G : Functional (𝓞 L) Plane) : (back (K := K) L G).dist = G.dist := by
  funext p q
  unfold Functional.dist Functional.ghzRate
  change Real.logb 2 (back (K := K) L G (push ![p,q] (ghz Bool))) =
    Real.logb 2 (G (push ![p,q] (ghz Bool)))
  rw [back_apply, map_push, map_ghz]

theorem minimal (F : Functional (𝓞 K) Plane) (h : F.IsMinimal) :
    ∃ G : Functional (𝓞 L) Plane, G.IsMinimal ∧ G.dist = F.dist ∧
      ∀ a, G (TensorClass.map (Trace.inc K L) a) = F a := by
  obtain ⟨E, extension⟩ := Trace.extend K L 0 F
  have old : back (K := K) L E = F := DFunLike.ext _ _ extension
  have dist : E.dist = F.dist := by rw [← back_dist (K := K), old]
  obtain ⟨G, le, gd, minimal⟩ := below E
  have same : (back (K := K) L G).dist = F.dist := by rw [back_dist, gd, dist]
  have belowF : ⇑(back (K := K) L G) ≤ F := fun a =>
    (le (TensorClass.map (Trace.inc K L) a)).trans (extension a).le
  have eq := belowF.antisymm (h.le_of_le same belowF)
  exact ⟨G, minimal, gd.trans dist, fun a => congrFun eq a⟩

/-- All old values, the entire normalized norm and minimality survive.
The last two properties come directly from the AAC minimality theorems. -/
theorem extend (F : GeodesicFunctional (𝓞 K)) (h : F.IsMinimal) :
    ∃ G : GeodesicFunctional (𝓞 L), G.norm = F.norm ∧ G.IsMinimal ∧ G.IsHomogeneous ∧
      G.ObeysLiouville ∧ ∀ a, G (TensorClass.map (Trace.inc K L) a) = F a := by
  obtain ⟨g, hg, gd, same⟩ := minimal L F.toFunctional h
  let G : GeodesicFunctional (𝓞 L) :=
    { toFunctional := g
      norm := F.norm
      norm_pos := F.norm_pos
      dist_eq_norm_sub := fun p q => by rw [gd, F.dist_eq_norm_sub] }
  have m : G.IsMinimal := hg
  exact ⟨G, rfl, m, Functional.IsMinimal.isHomogeneous (F := G) m,
    Functional.IsMinimal.obeysLiouville (F := G) m, same⟩

end V88.Tower
