import V88.AscentTrace
import V88.AscentDigits

/-! A trace list over the rational integers, and the half-target
approximation obtained from its single integral combination. -/
namespace V88.Ascent
open Finset NumberField Trace
open scoped NumberField.House
noncomputable section

variable {X : Type} [Fintype X] (L : Type) [Field L] [NumberField L]

abbrev integralTrace (u : X → 𝓞 L) (i : Trace.I L) :=
  Rat.ringOfIntegersEquiv ∘ readings ℚ L u i

theorem rat_dot (h : X → ℤ) (u : X → 𝓞 ℚ) :
    Rat.ringOfIntegersEquiv ((fun i => (h i : 𝓞 ℚ)) ⬝ᵥ u) =
      h ⬝ᵥ (Rat.ringOfIntegersEquiv ∘ u) := by
  simp [dotProduct]

theorem rational {B : ℝ} (u : X → 𝓞 L) (D : X → ℤ)
    (test : sees B u (fun i => (D i:𝓞 L))) (h : X → ℤ) (small : ∀ i, |(h i:ℝ)| ≤ B)
    (kill : ∀ i, h ⬝ᵥ integralTrace L u i = 0) : h ⬝ᵥ D = 0 := by
  have zero (i) : (fun j => (h j : 𝓞 ℚ)) ⬝ᵥ readings ℚ L u i = 0 := by
    apply Rat.ringOfIntegersEquiv.injective
    rw [rat_dot,map_zero]
    exact kill i
  have bounded (i) : ‖(h i : 𝓞 ℚ)‖ ≤ B := by
    simpa [House.norm_eq_house,RingOfIntegers.coe_eq_algebraMap] using small i
  have z := ground ℚ L u (fun i => (D i : 𝓞 ℚ))
    (by simpa [inc,Function.comp_def] using test) _ bounded zero
  have fin := congrArg Rat.ringOfIntegersEquiv z
  simpa [rat_dot,Function.comp_def] using fin

theorem transfer {b : ℤ} (pos : 0 < b) (u : X → 𝓞 L) (D : X → ℤ)
    {R ε : ℝ} (pr : 0 < R) (gap : (Fintype.card X : ℝ)^3/R < ε)
    (e : Fin (Fintype.card (Trace.I L)) ≃ Trace.I L)
    (fits : ∀ h : X → ℤ, (∀ x, |(h x:ℝ)| ≤ R) → ∀ i, |h ⬝ᵥ integralTrace L u i| < b)
    (test : sees R u (fun i => (D i:𝓞 L))) :
    ∃ (c : ℚ) (z : X → ℤ), 0 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 1 ∧
      ∀ i, |(D i:ℝ)/2 - ((c:ℝ)*store b (integralTrace L u ∘ e) i+z i)| < ε := by
  rcases odd_or_list pos (integralTrace L u ∘ e) D pr gap
      (fun h hh i => fits h hh (e i)) with ⟨h,hh,kill,odd⟩|alt
  · have zero := rational L u D test h hh (fun i => by
      obtain ⟨j,rfl⟩ := e.surjective i
      exact kill j)
    exact False.elim (odd (zero ▸ dvd_zero 2))
  · exact alt

end
end V88.Ascent
