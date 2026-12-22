import V88.AscentRow
import V88.House

/-! The list of traces with an integral basis detects short integral
forms on the ground field without any additional factors in the bound. -/
namespace V88.Ascent
open Finset NumberField Trace
open scoped NumberField.House
noncomputable section

variable {X : Type} [Fintype X] (K L : Type) [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L]

def readings (u : X → 𝓞 L) (i : Trace.I L) :=
  row K L (RingOfIntegers.basis L i) ∘ u

theorem read (u : X → 𝓞 L) (i : Trace.I L) (h : X → 𝓞 K) :
    h ⬝ᵥ readings K L u i =
      row K L (RingOfIntegers.basis L i) ((inc K L ∘ h) ⬝ᵥ u) := by
  rw [dotProduct_comm, dotProduct_comm (inc K L ∘ h),row_dot]
  rfl

theorem ground {B : ℝ} (u : X → 𝓞 L) (D : X → 𝓞 K)
    (test : sees B u (inc K L ∘ D)) (h : X → 𝓞 K) (small : ∀ i, ‖h i‖ ≤ B)
    (zero : ∀ i, h ⬝ᵥ readings K L u i = 0) : h ⬝ᵥ D = 0 := by
  have kill : (inc K L ∘ h) ⬝ᵥ u = 0 := by
    by_contra bad
    obtain ⟨i,hi⟩ := separates K L _ bad
    exact hi ((read K L u i h).symm.trans (zero i))
  have top := test _ (fun x => (map_norm K L (h x)).trans (small x)) kill
  apply map_injective K L
  simpa only [dotProduct,map_sum,map_mul,map_zero,inc,Function.comp_apply] using top

end
end V88.Ascent
