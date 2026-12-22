import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A quadratic form on a plane over a finite field of characteristic
two, with zero locus the origin. Its polar form is nonsingular. -/
namespace V88.Relabel
open Finset
open scoped Classical
noncomputable section

variable {F : Type} [Field F] [CharP F 2]

def quad (c : F) (x : F × F) := x.1^2 + x.1*x.2 + c*x.2^2
def cross (x y : F × F) := x.1*y.2+x.2*y.1

theorem choose_c (F : Type) [Field F] [CharP F 2] [Finite F] :
    ∃ c : F, ∀ t : F, t^2+t ≠ c := by
  by_contra! h
  have hs : Function.Surjective (fun t : F => t^2+t) := h
  have he := (Finite.injective_iff_surjective.mpr hs) (a₁ := 0) (a₂ := 1)
    (by simp [CharTwo.add_self_eq_zero])
  exact zero_ne_one he

theorem polar (c : F) (x y : F × F) :
    quad c (x+y) = quad c x + cross x y + quad c y := by
  simp only [quad,cross,Prod.fst_add,Prod.snd_add]
  have two : (2:F) = 0 := by
    simpa only [one_add_one_eq_two] using (CharTwo.add_self_eq_zero (1:F))
  rw [add_sq,add_sq,two]
  ring

theorem anisotropic (c : F) (hc : ∀ t : F, t^2+t ≠ c) (x : F × F) :
    quad c x = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_cases hz : x.2 = 0
    · simp [quad,hz] at h
      exact Prod.ext h hz
    · exfalso
      apply hc (x.1/x.2)
      rw [← sub_eq_zero,CharTwo.sub_eq_add]
      field_simp
      convert h using 1
      · unfold quad
        ring
      · rw [mul_zero]
  · rintro rfl
    simp [quad]

theorem diagonal (c : F) (hc : ∀ t : F, t^2+t ≠ c) (x y : F × F) :
    quad c (x+y) = 0 ↔ x = y := by
  rw [anisotropic c hc,← CharTwo.sub_eq_add,sub_eq_zero]

omit [CharP F 2] in
theorem onto (x : F × F) (hx : x ≠ 0) : Function.Surjective (cross x) := by
  intro t
  by_cases h : x.1 = 0
  · have hh : x.2 ≠ 0 := fun he => hx (Prod.ext h he)
    exact ⟨(t/x.2,0),by simp [cross]; field_simp⟩
  · exact ⟨(0,t/x.1),by simp [cross]; field_simp⟩

theorem signs (φ : AddChar F ℂ) (z : F) : φ z ^ 2 = 1 := by
  rw [sq,← φ.map_add_eq_mul,CharTwo.add_self_eq_zero,φ.map_zero_eq_one]

end
end V88.Relabel
