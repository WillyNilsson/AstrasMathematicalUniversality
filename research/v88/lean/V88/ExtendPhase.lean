import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.Algebra.BigOperators.Group.Finset.Pi

/-! A character on the valid words is the sum of local characters.
Use the injectivity of divisible abelian groups in additive notation. -/

namespace V88.Hyperbolic

open Finset
open scoped Classical

variable {V E I : Type} [AddCommGroup V] [AddCommGroup E] [DivisibleBy E ℤ]
    [Fintype I] {D : I → Type} [∀ i, AddCommGroup (D i)]

theorem separate (p : V →+ (∀ i, D i)) (hp : Function.Injective p)
    (χ : V →+ E) :
    ∃ c : ∀ i, D i →+ E, ∀ x, χ x = ∑ i, c i (p x i) := by
  let : Module.Injective ℤ E := (Module.Baer.of_divisible E).injective
  obtain ⟨f,h⟩ := Module.Injective.out p.toIntLinearMap hp χ.toIntLinearMap
  let single (i : I) := AddMonoidHom.mk' (Pi.single (M := D) i)
    (fun a b => Pi.single_add i a b)
  refine ⟨fun i => f.toAddMonoidHom.comp (single i),fun x => ?_⟩
  have he : (∑ i, single i (p x i)) = p x := by
    ext j
    let ev := AddMonoidHom.mk' (fun y : (∀ i, D i) => y j) (fun _ _ => rfl)
    change ev (∑ i, single i (p x i)) = p x j
    rw [map_sum, sum_eq_single j]
    · exact Pi.single_eq_same j _
    · exact fun i _ hij => Pi.single_eq_of_ne hij.symm _
    · simp
  change χ x = ∑ i, f (single i (p x i))
  rw [← map_sum, he]
  exact (h x).symm

end V88.Hyperbolic
