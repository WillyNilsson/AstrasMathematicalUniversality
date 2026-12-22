import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.Group.Subgroup.Ker

/-! Transform only the second argument of a bicharacter. The result
has no phases and its support is a subgroup even when the pairing is
degenerate. The Fourier matrix here is unnormalized. -/

namespace V88.Hyperbolic

open Finset
open scoped Classical
noncomputable section

variable {V A : Type} [AddCommGroup V] [AddCommGroup A]
    (p : V →+ A) (B : V →+ AddChar V ℂ)

def mismatch : V × AddChar A ℂ →+ AddChar V ℂ :=
  AddMonoidHom.mk' (fun t => B t.1 - t.2.compAddMonoidHom p) (by
    intro x y
    have hc : (x.2 + y.2).compAddMonoidHom p =
        x.2.compAddMonoidHom p + y.2.compAddMonoidHom p := by
      ext t
      simp only [AddChar.compAddMonoidHom_apply, AddChar.add_apply]
    simp only [Prod.fst_add, Prod.snd_add, map_add, hc]
    abel)

def code : AddSubgroup (V × AddChar A ℂ) := (mismatch p B).ker

theorem mem_code (x : V) (η : AddChar A ℂ) :
    (x,η) ∈ code p B ↔ B x = η.compAddMonoidHom p := by
  change B x - η.compAddMonoidHom p = 0 ↔ _
  exact sub_eq_zero

variable [Fintype V]

theorem fourier (x : V) (η : AddChar A ℂ) :
    (∑ y, B x y * η (-(p y))) =
      if (x,η) ∈ code p B then (Fintype.card V : ℂ) else 0 := by
  have he (y : V) : B x y * η (-(p y)) = (B x - η.compAddMonoidHom p) y := by
    rw [AddChar.sub_apply, AddChar.compAddMonoidHom_apply, map_neg p]
  simp_rw [he]
  rw [AddChar.sum_eq_ite]
  simp only [sub_eq_zero, mem_code]

variable [Fintype A]

theorem mass_row (hp : Function.Injective p) (x : V) :
    (∑ η : AddChar A ℂ, if (x,η) ∈ code p B then (Fintype.card V : ℂ) else 0)
     = (Fintype.card A : ℂ) := by
  simp_rw [← fourier p B x]
  rw [sum_comm]
  simp_rw [← mul_sum, AddChar.sum_apply_eq_ite]
  have h (y : V) : -(p y) = 0 ↔ y = 0 := by rw [neg_eq_zero, map_eq_zero_iff p hp]
  simp [h]

theorem size_code (hp : Function.Injective p) :
    Fintype.card (code p B) = Fintype.card A := by
  let c := code p B
  have t : (∑ z : V × AddChar A ℂ, if z ∈ c then (Fintype.card V : ℂ) else 0)
      = (Fintype.card V : ℂ) * (Fintype.card A : ℂ) := by
    rw [Fintype.sum_prod_type]
    simp only [c, mass_row p B hp, sum_const, card_univ, nsmul_eq_mul]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm] at t
  have hcard : Fintype.card c = (univ.filter fun z => z ∈ c).card := by
    exact Fintype.card_subtype (fun z => z ∈ c)
  change Fintype.card c = _
  rw [hcard]
  exact_mod_cast mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) t

end
end V88.Hyperbolic
