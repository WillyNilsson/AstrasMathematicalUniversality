import V87.FiniteWindow

/-!
Direct transfer between two tensor size functions. Three length
equations work for every jointly injective pair of balanced reports,
including the off-diagonal pairs on three symbols.
-/

open Tensor NumberField Real Finset
open OAI.NumberTheory.ExtendedRiemannHypothesis

noncomputable section

namespace V87.Coupled

variable {K L : Type} [Field K] [Field L] [NumberField L]
  (p : PlanePrice (trivAV K)) (F : GeodesicFunctional (𝓞 L)) [F.IsHomogeneous]
  {I : Type} [Fintype I] (r : I → ℝ) (u v : I → Plane)
  (x y : Triangle.Point)

theorem transfer {Ω X Y D E : Type} [Fintype Ω] [Nonempty Ω]
    [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y]
    [Fintype D] [Nonempty D] [Fintype E] [Nonempty E]
    (f : Ω ≃ X × D) (g : Ω ≃ Y × E)
    (det : Function.Injective fun s => ((f s).1, (g s).1))
    (h₁ : dist 0 x = ∑ i, r i * F.dist 0 (u i))
    (h₂ : dist 0 y = ∑ i, r i * F.dist 0 (v i))
    (h₃ : dist x y = ∑ i, r i * F.dist (u i) (v i)) :
    p.center (FiniteRegion.duplicate x y (fun s => (f s).1) (fun s => (g s).1)) =
      ∑ i, r i * log ((Region.duplicate (u i) (v i)
        (fun s => (f s).1) (fun s => (g s).1)).size F 1) := by
  rw [FiniteRegion.duplicate_size p x y f g det, h₁, h₂, h₃]
  simp_rw [Region.duplicate_size F _ _ f g det]
  simp only [Region.formula, Region.cost, div_eq_mul_inv, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

/-- Each row contains the other two symbols. -/
abbrev Slots := Fin 3 × Bool

def left : Slots ≃ Fin 3 × Bool := Equiv.refl _

def offset (b : Bool) : Fin 3 := if b then 2 else 1

def right : Slots ≃ Fin 3 × Bool where
  toFun s := (s.1 + offset s.2, s.2)
  invFun s := (s.1 - offset s.2, s.2)
  left_inv s := by simp
  right_inv s := by simp

theorem distinct : ∀ s, (left s).1 ≠ (right s).1 := by decide

theorem determine : Function.Injective fun s => ((left s).1, (right s).1) := by
  unfold Function.Injective
  decide

theorem possible : ∀ a b : Fin 3, a ≠ b → ∃ s, (left s).1 = a ∧ (right s).1 = b := by decide

theorem no_bit : ¬∃ d : Fin 3 → Bool,
    Function.Injective (fun s => ((left s).1,d (right s).1)) := by
  rintro ⟨d,h⟩
  have one : d 1 ≠ d 2 := by
    intro eq
    have := h (a₁ := (0,false)) (a₂ := (0,true)) (Prod.ext rfl eq)
    contradiction
  have two : d 2 ≠ d 0 := by
    intro eq
    have := h (a₁ := (1,false)) (a₂ := (1,true)) (Prod.ext rfl eq)
    contradiction
  have three : d 0 ≠ d 1 := by
    intro eq
    have := h (a₁ := (2,false)) (a₂ := (2,true)) (Prod.ext rfl eq)
    contradiction
  cases h₀ : d 0 <;> cases h₁ : d 1 <;> cases h₂ : d 2 <;> simp_all

theorem six :
    p.center (FiniteRegion.duplicate x y (fun s => (left s).1) (fun s => (right s).1)) =
      (dist 0 x + dist 0 y + dist x y) / 2 * log 6 + dist x y * log 3 := by
  rw [FiniteRegion.duplicate_size p x y left right determine]
  simp [Region.formula, Region.cost, Slots]
  ring

end V87.Coupled
