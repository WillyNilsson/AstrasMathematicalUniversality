import V87.Region
import V87.Triangle

/-!
Place the same records at the original sites 0, x, y and at their
translates by x-y. At x both reports meet. An injective joint report
therefore gives a third complete label at x.
-/

open Tensor TopologicalSpace NumberField Gaussian Gaussian.Layout Real
open scoped Pointwise

noncomputable section

namespace V87.Region

abbrev core (x y : Plane) : NonemptyCompacts Plane := {0, x - y, x}
abbrev first (x y : Plane) : NonemptyCompacts Plane := {0, x - y, x, x - y + x}
abbrev second (x y : Plane) : NonemptyCompacts Plane := {0, x - y, x, y}

private theorem first_sum (x y : Plane) :
    first x y = ({0, x - y} : NonemptyCompacts Plane) + {0, x} := by
  ext p
  constructor
  · intro h
    simp [first] at h
    rcases h with h|h|h|h <;> subst p
    · exact ⟨0, by simp, 0, by simp, zero_add _⟩
    · exact ⟨x - y, by simp, 0, by simp, add_zero _⟩
    · exact ⟨0, by simp, x, by simp, zero_add _⟩
    · exact ⟨x - y, by simp, x, by simp, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    simp at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [first]

private theorem second_sum (x y : Plane) :
    second x y = ({0, x - y} : NonemptyCompacts Plane) + {0, y} := by
  ext p
  constructor
  · intro h
    simp [second] at h
    rcases h with h|h|h|h <;> subst p
    · exact ⟨0, by simp, 0, by simp, zero_add _⟩
    · exact ⟨x - y, by simp, 0, by simp, add_zero _⟩
    · exact ⟨x - y, by simp, y, by simp, sub_add_cancel _ _⟩
    · exact ⟨0, by simp, y, by simp, zero_add _⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    simp at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> simp [second]

private theorem union_sum (x y : Plane) :
    first x y ⊔ second x y = ({0, x-y} : NonemptyCompacts Plane) + {0, x, y} := by
  rw [first_sum, second_sum]
  ext p
  constructor
  · rintro (⟨a,ha,b,hb,e⟩|⟨a,ha,b,hb,e⟩) <;>
      exact ⟨a,ha,b,by simp at hb ⊢; tauto,e⟩
  · rintro ⟨a,ha,b,hb,e⟩
    simp at hb
    rcases hb with h|h|h
    · exact .inl ⟨a,ha,b,by simp [h],e⟩
    · exact .inl ⟨a,ha,b,by simp [h],e⟩
    · exact .inr ⟨a,ha,b,by simp [h],e⟩

variable {K : Type} [Field K] [NumberField K] (F : GeodesicFunctional (𝓞 K))
  [F.IsHomogeneous]

theorem rates (x y : Plane) :
    F.ghzRateOn (core x y) = (F.dist 0 x + F.dist 0 y + F.dist x y) / 2 ∧
    F.ghzRateOn (first x y) = F.dist x y + F.dist 0 x ∧
    F.ghzRateOn (second x y) = F.dist x y + F.dist 0 y ∧
    F.ghzRateOn (first x y ⊔ second x y) + F.ghzRateOn (core x y) =
      F.ghzRateOn (first x y) + F.ghzRateOn (second x y) := by
  have t := Triangle.rate F 0 (x-y) x
  have s := Triangle.rate F 0 x y
  have h : F.dist 0 (x-y) = F.dist x y := by
    rw [F.dist_eq_norm_sub, F.dist_eq_norm_sub, sub_zero, ← neg_sub x y, map_neg_eq_map]
  have k : F.dist (x-y) x = F.dist 0 y := by simp [F.dist_eq_norm_sub]
  rw [union_sum, first_sum, second_sum]
  simp only [core, F.ghzRateOn_add, F.ghzRateOn_pair, h]
  rw [h, k, F.dist_comm x 0] at t
  rw [F.dist_comm y 0] at s
  exact ⟨by linarith, trivial, trivial, by linarith⟩

variable {Ω X Y D E : Type}

def duplicate (x y : Plane) (u : Ω → X) (v : Ω → Y) : Layout Ω :=
  ((discreteOn {0,x-y} Ω).refineByFibres u {x, x-y+x}).refineByFibres v {y,x}

variable [Fintype Ω] [Nonempty Ω] [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
  [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]

def formula (a b c : ℝ) (Ω X Y : Type) [Fintype Ω] [Fintype X] [Fintype Y] :=
  cost ((a + b + c) / 2) (c + a) (c + b) Ω X Y

theorem duplicate_size (x y : Plane) (f : Ω ≃ X × D) (g : Ω ≃ Y × E)
    (det : Function.Injective fun s => ((f s).1, (g s).1)) :
    log ((duplicate x y (fun s => (f s).1) (fun s => (g s).1)).size F 1) =
      formula (F.dist 0 x) (F.dist 0 y) (F.dist x y) Ω X Y := by
  have ab : core x y ≤ first x y := by intro p h; simp [core,first] at h ⊢; tauto
  have ac : core x y ≤ second x y := by intro p h; simp [core,second] at h ⊢; tauto
  obtain ⟨a,b,c,add⟩ := rates F x y
  have price := size F ab ac add f g
  rw [a,b,c] at price
  refine Eq.trans (congrArg log (le_antisymm ?_ ?_)) price
  · apply size_le_of_partitionAt F
    intro p s t h
    exact ⟨⟨fun hp => h.1.1 (by simp at hp; simp [core]; tauto),
      fun hp => h.1.2 (by simp at hp; simp [first]; tauto)⟩,
      fun hp => h.2 (by simp at hp; simp [second]; tauto)⟩
  · apply size_le_of_partitionAt F
    intro p s t h
    have same : p ∈ core x y → s = t := by
      intro hp
      simp [core] at hp
      rcases hp with hp|hp|hp
      · exact h.1.1 (by simp [hp])
      · exact h.1.1 (by simp [hp])
      · exact det (Prod.ext (h.1.2 (by simp [hp])) (h.2 (by simp [hp])))
    refine ⟨⟨same, ?_⟩, ?_⟩
    · intro hp
      by_cases z : p ∈ core x y
      · exact congrArg (fun s => (f s).1) (same z)
      · exact h.1.2 (by simp [first,core] at hp z ⊢; tauto)
    · intro hp
      by_cases z : p ∈ core x y
      · exact congrArg (fun s => (g s).1) (same z)
      · exact h.2 (by simp [second,core] at hp z ⊢; tauto)

end V87.Region
